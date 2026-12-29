(* BSIM7_4428.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4428) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85650243236 ops=52606464 p=6 *)
Lemma bsim_4428_00 : halts (TM_from_str "1RB---_1RC0LD_1LD0RG_1RC1LE_1LB1LF_0LB0LG_1LA0RC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 52606480). vm_cast_no_check (eq_refl (Some true)). Qed.
