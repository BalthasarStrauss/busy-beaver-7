(* SBC7_10211.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10211) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_10211_00 : ~halts (TM_from_str "1RB1LG_0RC0LA_1RD0RB_1LE1RA_0LA1LF_0RD---_0LB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10211_01 : ~halts (TM_from_str "1RB1LG_0RC0LA_1RD0RE_1RE0LE_0RF0LG_1LG1RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10211_02 : ~halts (TM_from_str "1RB1LG_0RC0LB_0LD0RG_1LE0RB_1RC1LF_0RB0RA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_10211_03 : ~halts (TM_from_str "1RB1LG_0RC0LB_0RD---_1LE0RF_0LF0LE_0LA0RG_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RB_0LD---_1RE0LF_0RF0RE_0RA0LG_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_10211_04 : ~halts (TM_from_str "1RB1LG_0RC0LB_0RD0LE_1LE0RF_0LF1LB_1RE0LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RB_0LD0RE_1RE0LF_0RF1RB_1LE0RA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1;0;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001110 d1=011110 d1a=01 *)
Lemma sbc7_10211_05 : ~halts (TM_from_str "1RB1LG_0RC0LB_0RD1RB_1LE0RF_0LF0LE_0LA0RC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RB_0LD1LB_1RE0LF_0RF0RE_0RA0LC_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;0] [0;1;1;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10211_06 : ~halts (TM_from_str "1RB1LG_0RC0LB_1LD0RF_1LE---_0LA1RB_0RE0RE_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RB_1RD0LF_1RE---_0RA1LB_0LE0LE_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_10211_07 : ~halts (TM_from_str "1RB1LG_0RC0LB_1LD0RF_1LE---_0LA1RB_0RE0RE_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RB_1RD0LF_1RE---_0RA1LB_0LE0LE_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_10211_08 : ~halts (TM_from_str "1RB1LG_0RC0LB_1LD0RF_1LE---_0LA1RB_0RE0RE_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RB_1RD0LF_1RE---_0RA1LB_0LE0LE_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10211_09 : ~halts (TM_from_str "1RB1LG_0RC0LB_1LD0RF_1LE---_0LA1RB_0RE0RE_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RB_1RD0LF_1RE---_0RA1LB_0LE0LE_0RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10211_10 : ~halts (TM_from_str "1RB1LG_0RC0LB_1LD0RF_1LE---_0LA1RB_0RE1LF_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RB_1RD0LF_1RE---_0RA1LB_0LE1RF_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10211_11 : ~halts (TM_from_str "1RB1LG_0RC0LB_1LD0RF_1LE---_0LA1RB_0RE1LF_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RB_1RD0LF_1RE---_0RA1LB_0LE1RF_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_10211_12 : ~halts (TM_from_str "1RB1LG_0RC0LB_1LD0RF_1LE---_0LA1RB_0RE1LF_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RB_1RD0LF_1RE---_0RA1LB_0LE1RF_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10211_13 : ~halts (TM_from_str "1RB1LG_0RC0LB_1LD0RF_1LE---_0LA1RB_0RE1RB_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RB_1RD0LF_1RE---_0RA1LB_0LE1LB_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10211_14 : ~halts (TM_from_str "1RB1LG_0RC0LB_1LD0RF_1LE---_0LA1RB_0RE1RB_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RB_1RD0LF_1RE---_0RA1LB_0LE1LB_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.
