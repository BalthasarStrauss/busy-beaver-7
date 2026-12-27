(* BSIM7_2066.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2066) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74047420774853 ops=29584921 p=12 *)
Lemma bsim_2066_00 : halts (TM_from_str "1RB0LC_0RC1LF_1RD1RG_0RE0RA_1LF1RA_0LB0LF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29584937). vm_cast_no_check (eq_refl (Some true)). Qed.
