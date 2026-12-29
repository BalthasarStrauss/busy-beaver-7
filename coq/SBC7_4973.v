(* SBC7_4973.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4973) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4973_00 : ~halts (TM_from_str "1RB0RB_0RC1LC_1LD0RE_0RE---_1RA0LF_1LG0LD_1RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4973_01 : ~halts (TM_from_str "1RB0RB_0RC1LC_1LD1RA_0LE0RF_1LA1LF_0RA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1RC_1RD1LA_0RE0LF_1RA1RF_0LA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;0;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4973_02 : ~halts (TM_from_str "1RB0RB_0RC1LC_1LD1RA_0LE0RF_1LA1LF_1LB0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1RC_1RD1LA_0RE0LF_1RA1RF_1RB0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;0;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4973_03 : ~halts (TM_from_str "1RB0RB_0RC1LC_1LD1RA_0LE0RF_1LA1LF_1RA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1RC_1RD1LA_0RE0LF_1RA1RF_1LA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;0;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4973_04 : ~halts (TM_from_str "1RB0RB_0RC1LC_1LD1RA_0LE0RF_1LA1LF_1RB0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1RC_1RD1LA_0RE0LF_1RA1RF_1LB0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;0;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4973_05 : ~halts (TM_from_str "1RB0RB_0RC1LD_0LD0RF_1RC0LE_1LD1RE_1RA0RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4973_06 : ~halts (TM_from_str "1RB0RB_0RC1LD_0LD0RF_1RC0LE_1LD1RE_1RA0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4973_07 : ~halts (TM_from_str "1RB0RB_0RC1LD_0LD0RF_1RC0LE_1LD1RE_1RA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4973_08 : ~halts (TM_from_str "1RB0RB_0RC1LD_0LD0RF_1RC0LE_1LD1RE_1RA0RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4973_09 : ~halts (TM_from_str "1RB0RB_0RC1LD_0LD0RF_1RC0LE_1LD1RE_1RA1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4973_10 : ~halts (TM_from_str "1RB0RB_0RC1LD_0LD0RF_1RC0LE_1LD1RE_1RA1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4973_11 : ~halts (TM_from_str "1RB0RB_0RC1LD_0LD0RF_1RC0LE_1LD1RE_1RA1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4973_12 : ~halts (TM_from_str "1RB0RB_0RC1LD_0LD0RF_1RC0LE_1LD1RE_1RA1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4973_13 : ~halts (TM_from_str "1RB0RB_0RC1LD_0LD0RF_1RC0LE_1LD1RE_1RA1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4973_14 : ~halts (TM_from_str "1RB0RB_0RC1LD_0LD0RG_1RC0LE_1LD0RF_1LA---_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
