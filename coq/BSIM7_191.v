(* BSIM7_191.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 191) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54395412853278 ops=73395252 p=12 *)
Lemma bsim_191_00 : halts (TM_from_str "1RB0RA_1LC1RA_0LF1LD_1LE0RF_1LB1LG_1RF0LB_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 73395268). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=755905120472 ops=78116707 p=12 *)
Lemma bsim_191_01 : halts (TM_from_str "1RB---_1RC0LE_0RD1RD_1LB0RF_0RA0LB_0RG1RA_0LD0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 78116723). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=376603011973190 ops=84506465 p=12 *)
Lemma bsim_191_02 : halts (TM_from_str "1RB1LG_0RC0RB_1LD1LA_0LE1LC_1LF0RC_0LA0RD_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 84506481). vm_cast_no_check (eq_refl (Some true)). Qed.
