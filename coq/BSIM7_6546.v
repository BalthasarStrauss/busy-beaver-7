(* BSIM7_6546.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6546) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12151506774477 ops=27927536 p=12 *)
Lemma bsim_6546_00 : halts (TM_from_str "1RB---_1RC0LB_0RD0RE_0LD1LB_1RF1LA_1RG1LB_1LB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27927552). vm_cast_no_check (eq_refl (Some true)). Qed.
