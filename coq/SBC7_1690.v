(* SBC7_1690.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1690) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_1690_00 : ~halts (TM_from_str "1RB0LB_1RC0RA_1RD1LA_1LE0LB_1LF1LE_1LA1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LA_1LD1RA_1RE0RB_1RF1RE_1RA1RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_1690_01 : ~halts (TM_from_str "1RB0LB_1RC0RA_1RD1LD_1LE0LB_1LF1LE_1LA1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LA_1LD1RD_1RE0RB_1RF1RE_1RA1RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111010 d1=111111 d1a=- *)
Lemma sbc7_1690_02 : ~halts (TM_from_str "1RB0LB_1RC0RA_1RD1RE_1LE1RA_0RA0LF_---0LG_1LA1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1690_03 : ~halts (TM_from_str "1RB0LB_1RC0RB_1LD0LG_1RA0LE_1LA1LF_0LC---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LB_1RD0RG_1LA0RE_1RA1RF_0RC---_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_1690_04 : ~halts (TM_from_str "1RB0LB_1RC0RC_0LD0LF_0RA1LE_0LA1LF_1LA0RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LC_0RD0RF_0LA1RE_0RA1RF_1RA0LG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_1690_05 : ~halts (TM_from_str "1RB0LB_1RC0RC_0LD0LF_0RA1LE_0LC1LF_1LA0RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LC_0RD0RF_0LA1RE_0RC1RF_1RA0LG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_1690_06 : ~halts (TM_from_str "1RB0LB_1RC0RC_0LD0LF_0RG1LE_0LC1LF_1LA0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LC_0RD0RF_0LG1RE_0RC1RF_1RA0LD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_1690_07 : ~halts (TM_from_str "1RB0LB_1RC0RC_0LD0LG_0RA1LE_0LC1LF_1LA---_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LC_0RD0RG_0LA1RE_0RC1RF_1RA---_1RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_1690_08 : ~halts (TM_from_str "1RB0LB_1RC0RC_0LD1LF_0RA1LE_0LA1LE_0LG0RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LC_0RD1RF_0LA1RE_0RA1RE_0RG0LB_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1690_09 : ~halts (TM_from_str "1RB0LB_1RC0RC_0LD1RG_---1LE_0LF1LE_1RB1RG_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1690_10 : ~halts (TM_from_str "1RB0LB_1RC0RC_1LD0LE_1RF0LA_---0RD_0RG0LA_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1690_11 : ~halts (TM_from_str "1RB0LB_1RC0RC_1RD1LC_0LC1RE_0RB0LF_0LA1LG_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_1690_12 : ~halts (TM_from_str "1RB0LB_1RC0RD_0LD0LG_1RB0LE_1LA0RF_1LG---_1LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LD_0RD0RG_1LB0RE_1RA0LF_1RG---_1RE1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_1690_13 : ~halts (TM_from_str "1RB0LB_1RC0RD_0LD0RG_1RB1LE_0RG1LF_1LA---_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LD_0RD0LG_1LB1RE_0LG1RF_1RA---_1RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_1690_14 : ~halts (TM_from_str "1RB0LB_1RC0RD_0LD1LA_0LG0LE_1LA1RF_1LG---_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LD_0RD1RA_0RG0RE_1RA1LF_1RG---_0LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.
