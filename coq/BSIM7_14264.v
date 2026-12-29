(* BSIM7_14264.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14264) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64808098310000 ops=24274094 p=7 *)
Lemma bsim_14264_00 : halts (TM_from_str "1RB0RC_1LC0RF_1LA1LD_0RE0LE_0RG1LF_1RA1RD_1LB---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 24274110). vm_cast_no_check (eq_refl (Some true)). Qed.
