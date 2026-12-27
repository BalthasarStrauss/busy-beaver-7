(* BSIM7_6202.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6202) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=110565859924 ops=37606961 p=12 *)
Lemma bsim_6202_00 : halts (TM_from_str "1RB1RA_1RC0RF_1LD1RF_1LE0LE_0LF1LC_1RG0RC_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37606977). vm_cast_no_check (eq_refl (Some true)). Qed.
