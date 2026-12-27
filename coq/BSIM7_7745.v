(* BSIM7_7745.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7745) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45754710523489 ops=29484190 p=12 *)
Lemma bsim_7745_00 : halts (TM_from_str "1RB0RD_1RC1RD_1RD1RG_0RE0LE_1LF1RC_1LA0LF_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29484206). vm_cast_no_check (eq_refl (Some true)). Qed.
