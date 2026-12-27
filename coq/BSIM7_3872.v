(* BSIM7_3872.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3872) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87624670878905 ops=32789901 p=7 *)
Lemma bsim_3872_00 : halts (TM_from_str "1RB---_1LB0RC_1RA1RD_0RE1RC_1LF0LC_1LG0LF_1RC1LF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 32789917). vm_cast_no_check (eq_refl (Some true)). Qed.
