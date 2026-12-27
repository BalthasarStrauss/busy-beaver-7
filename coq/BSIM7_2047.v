(* BSIM7_2047.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2047) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51751970631016 ops=29370985 p=12 *)
Lemma bsim_2047_00 : halts (TM_from_str "1RB1LC_0LC0RE_1RE0RD_1LE0RF_0LF1RA_1RG0LE_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29371001). vm_cast_no_check (eq_refl (Some true)). Qed.
