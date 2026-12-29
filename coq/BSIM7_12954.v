(* BSIM7_12954.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12954) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35822065210902 ops=20948850 p=12 *)
Lemma bsim_12954_00 : halts (TM_from_str "1RB1RG_1RC---_0RD1RA_1LE1RE_1LF1RC_1RC0LF_0RF1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20948866). vm_cast_no_check (eq_refl (Some true)). Qed.
