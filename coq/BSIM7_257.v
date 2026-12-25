(* BSIM7_257.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 257) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21076867347 ops=22321770 p=10 *)
Lemma bsim_257_00 : halts (TM_from_str "1RB1RC_0RC---_1LD0RF_0RE0LE_1LG0RF_1LG1RA_1LC0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22321786). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=98194696793 ops=29884563 p=12 *)
Lemma bsim_257_01 : halts (TM_from_str "1RB---_1LC1RE_1LD1LC_1RB1LF_1RB0RD_0LG1LA_0RB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29884579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27658878425505 ops=30305999 p=12 *)
Lemma bsim_257_02 : halts (TM_from_str "1RB0LB_1RC1RD_0RD1RB_1LE0RF_0LA0LD_1LD0RG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30306015). vm_cast_no_check (eq_refl (Some true)). Qed.
