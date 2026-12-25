(* BSIM7_179.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 179) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=145806917949 ops=31278622 p=12 *)
Lemma bsim_179_00 : halts (TM_from_str "1RB0LG_0LC1LB_---1LD_1RE0LA_1RA1RF_1RE1LG_1LF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31278638). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=52948504743444 ops=31844096 p=12 *)
Lemma bsim_179_01 : halts (TM_from_str "1RB0RC_0RC1LD_1RD1LC_1LE0RA_0LG1LF_1LB---_0RF1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31844112). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=63846573774224 ops=32422544 p=12 *)
Lemma bsim_179_02 : halts (TM_from_str "1RB1LE_1RC1RF_1RD0RA_1LE0LC_0RG1LD_0RG0LE_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32422560). vm_cast_no_check (eq_refl (Some true)). Qed.
