(* BSIM7_675.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 675) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14535460618860 ops=22135641 p=9 *)
Lemma bsim_675_00 : halts (TM_from_str "1RB1RF_1RC0LC_1LD1RE_1LB0LD_0RA0RG_1LE---_1LB0LD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22135657). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=25965871293235 ops=22210981 p=12 *)
Lemma bsim_675_01 : halts (TM_from_str "1RB---_1RC1RB_0LD0RB_1LF0RE_1LE0LC_0LA0LG_0RC1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22210997). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=41700325880447 ops=22244972 p=12 *)
Lemma bsim_675_02 : halts (TM_from_str "1RB1LC_1RC0LA_1RD0LC_0RE0RG_1LF1RA_1LC0RB_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22244988). vm_cast_no_check (eq_refl (Some true)). Qed.
