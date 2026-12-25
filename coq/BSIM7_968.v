(* BSIM7_968.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 968) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72085809557656 ops=26987862 p=12 *)
Lemma bsim_968_00 : halts (TM_from_str "1RB1RE_1LC0RA_1LE0LD_0LB1LG_0RF0RE_1LA1LA_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26987878). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13905022063397 ops=27050145 p=7 *)
Lemma bsim_968_01 : halts (TM_from_str "1RB0LB_1LC1LG_0LA0LD_1RE0RF_1RF0LB_1LB1RD_---1LE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 27050161). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11728275059296 ops=27071849 p=11 *)
Lemma bsim_968_02 : halts (TM_from_str "1RB0RE_1RC0RD_1LD---_1LA1RA_1LF1LA_1LG1LF_1RE0LG") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 27071865). vm_cast_no_check (eq_refl (Some true)). Qed.
