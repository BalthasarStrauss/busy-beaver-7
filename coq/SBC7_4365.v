(* SBC7_4365.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4365) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4365_00 : ~halts (TM_from_str "1RB0LG_0RC0RC_0RD0LA_1RE0LE_1LF0RA_1RA1RG_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4365_01 : ~halts (TM_from_str "1RB0LG_0RC0RC_0RD0RB_1LE1RA_0LF---_0LA1LE_0LB1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4365_02 : ~halts (TM_from_str "1RB0LG_0RC0RC_0RD1LA_1RE0LE_1LF0RA_1RA1LC_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4365_03 : ~halts (TM_from_str "1RB0LG_0RC0RC_0RD1LA_1RE0LE_1LF0RA_1RA1RG_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4365_04 : ~halts (TM_from_str "1RB0LG_0RC0RC_1LD0RC_0RE0LF_1LF1RC_1LA---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LC_1RD0LC_0LE0RF_1RF1LC_1RA---_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4365_05 : ~halts (TM_from_str "1RB0LG_0RC0RC_1LD0RC_0RE0LF_1LF1RC_1LA---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LC_1RD0LC_0LE0RF_1RF1LC_1RA---_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4365_06 : ~halts (TM_from_str "1RB0LG_0RC0RC_1LD0RC_0RE0LF_1LF1RC_1LA---_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LC_1RD0LC_0LE0RF_1RF1LC_1RA---_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4365_07 : ~halts (TM_from_str "1RB0LG_0RC0RC_1LD0RC_0RE0LF_1LF1RC_1LA---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LC_1RD0LC_0LE0RF_1RF1LC_1RA---_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_4365_08 : ~halts (TM_from_str "1RB0LG_0RC0RC_1LD1RE_1LE---_1LF0LE_1LA0RG_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LC_1RD1LE_1RE---_1RF0RE_1RA0LG_0RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4365_09 : ~halts (TM_from_str "1RB0LG_0RC0RC_1LD1RF_1LE---_1LA0LD_0LG1LF_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LC_1RD1LF_1RE---_1RA0RD_0RG1RF_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4365_10 : ~halts (TM_from_str "1RB0LG_0RC0RC_1LD1RF_1LE0LC_1LA0LF_0RE1LE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LC_1RD1LF_1RE0RC_1RA0RF_0LE1RE_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4365_11 : ~halts (TM_from_str "1RB0LG_0RC0RC_1LD1RG_0LE---_0LF0LD_1LB1LC_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LC_1RD1LG_0RE---_0RF0RD_1RB1RC_0LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4365_12 : ~halts (TM_from_str "1RB0LG_0RC0RC_1RD0LD_1LE0RB_0RD1LF_1LA1RB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4365_13 : ~halts (TM_from_str "1RB0LG_0RC0RC_1RD0RC_1LE0RB_0LF0LD_1LA1RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100011 d1=111011 d1a=111 *)
Lemma sbc7_4365_14 : ~halts (TM_from_str "1RB0LG_0RC0RC_1RD0RF_1LE---_0LA1LD_0RA0LF_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LC_1LD0LF_1RE---_0RA1RD_0LA0RF_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;1] [1;1;1;0;1;1] [1;0;0;1;0;0] [1;1;1] [0;1;1] 15000%N. Qed.
