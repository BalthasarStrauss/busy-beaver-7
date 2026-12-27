(* BSIM7_8947.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8947) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89598570820184 ops=41161591 p=9 *)
Lemma bsim_8947_00 : halts (TM_from_str "1RB0LB_1RC1RG_1LD1RC_0LF0LE_1RA0LC_0RA1RB_0RF---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 41161607). vm_cast_no_check (eq_refl (Some true)). Qed.
