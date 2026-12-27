(* BSIM7_8839.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8839) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56958314087887 ops=40757804 p=12 *)
Lemma bsim_8839_00 : halts (TM_from_str "1RB---_1RC0RD_1LB1RC_0RA1RE_1LF1RG_0LD0LF_0RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40757820). vm_cast_no_check (eq_refl (Some true)). Qed.
