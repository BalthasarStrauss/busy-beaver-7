(* BSIM7_11954.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11954) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28453712919 ops=23029703 p=12 *)
Lemma bsim_11954_00 : halts (TM_from_str "1RB0LE_1LC1RA_---1LD_1RB1LD_1RF1LA_1RG1RC_1LE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23029719). vm_cast_no_check (eq_refl (Some true)). Qed.
