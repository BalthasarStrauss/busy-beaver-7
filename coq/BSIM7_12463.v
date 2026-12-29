(* BSIM7_12463.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12463) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1085688002436 ops=24988338 p=7 *)
Lemma bsim_12463_00 : halts (TM_from_str "1RB0LF_1RC0LE_1RD0RD_0RE1RA_1RF1RC_1RG1LA_1LF---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 24988354). vm_cast_no_check (eq_refl (Some true)). Qed.
