(* BSIM7_979.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 979) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70528666577828 ops=30254028 p=12 *)
Lemma bsim_979_00 : halts (TM_from_str "1RB0LA_0LC0RC_1RD1LA_1LA0RE_1LF1RG_0RC0RG_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30254044). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=52825204541857 ops=30337577 p=10 *)
Lemma bsim_979_01 : halts (TM_from_str "1RB1LD_1LC1LE_---1RD_0LB1LB_1LF0LA_1RG1RF_1LA0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 30337593). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=45221127925079 ops=30449899 p=12 *)
Lemma bsim_979_02 : halts (TM_from_str "1RB1RB_1LC0RE_1LF1LD_1LE0LC_1RA1RF_0RE0RG_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30449915). vm_cast_no_check (eq_refl (Some true)). Qed.
