(* BSIM7_4958.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4958) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=190878373085706 ops=69720568 p=12 *)
Lemma bsim_4958_00 : halts (TM_from_str "1RB---_0RC1RA_1RD1RB_0RE1RD_1LF1RC_0LG0LF_1RC1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 69720584). vm_cast_no_check (eq_refl (Some true)). Qed.
