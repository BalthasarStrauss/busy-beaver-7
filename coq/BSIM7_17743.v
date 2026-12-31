(* BSIM7_17743.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17743) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10585008941318 ops=24833566 p=12 *)
Lemma bsim_17743_00 : halts (TM_from_str "1RB---_1RC0RF_0RD1LD_1LB0LE_1RA0LC_0RG1RE_0LB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24833582). vm_cast_no_check (eq_refl (Some true)). Qed.
