(* BSIM7_655.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 655) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80064134037696 ops=28556905 p=12 *)
Lemma bsim_655_00 : halts (TM_from_str "1RB1RG_0RC0RB_1LD1LG_0LE---_1LA0RF_1RB1RB_1LE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28556921). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=37124579253205 ops=28612239 p=8 *)
Lemma bsim_655_01 : halts (TM_from_str "1RB0RA_0LC1RA_1RA1LD_1LE1LF_1LB---_0LG1LD_0RB1LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28612255). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=115780214857 ops=28659103 p=12 *)
Lemma bsim_655_02 : halts (TM_from_str "1RB1RE_0RC1LG_1LD0LD_1RA0RA_1LF0LB_---1LE_1RF1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28659119). vm_cast_no_check (eq_refl (Some true)). Qed.
