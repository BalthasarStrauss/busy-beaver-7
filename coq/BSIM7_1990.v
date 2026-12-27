(* BSIM7_1990.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1990) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83088621639691 ops=28724102 p=7 *)
Lemma bsim_1990_00 : halts (TM_from_str "1RB0LG_1RC---_1RD0RC_0RE0LG_1LF1RA_1LD1LF_0RE0LF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 28724118). vm_cast_no_check (eq_refl (Some true)). Qed.
