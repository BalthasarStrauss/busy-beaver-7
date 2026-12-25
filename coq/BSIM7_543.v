(* BSIM7_543.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 543) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=126329339423 ops=30970517 p=12 *)
Lemma bsim_543_00 : halts (TM_from_str "1RB1LC_0LA0RD_1LA0LD_1LE1RE_0RF1RG_0LD1RC_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30970533). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=126329362064 ops=30983274 p=12 *)
Lemma bsim_543_01 : halts (TM_from_str "1RB0RD_1LC1RA_0RB0LD_1RE1LE_0LF1LG_0RB1LA_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30983290). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=65645354168 ops=31304397 p=12 *)
Lemma bsim_543_02 : halts (TM_from_str "1RB1LC_1RC0LE_1LA0LD_1LC1RG_---1RF_1RE0RD_1LE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31304413). vm_cast_no_check (eq_refl (Some true)). Qed.
