(* SBC7_17764.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17764) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17764_00 : ~halts (TM_from_str "1RB0LB_0LC1LB_0RE0LD_1LA---_1LF1LG_1LC0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RB_0LE0RD_1RA---_1RF1RG_1RC0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17764_01 : ~halts (TM_from_str "1RB0LB_0LC1LE_1RE0LD_1LA---_1LG1RF_1LC0RB_0RG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RE_1LE0RD_1RA---_1RG1LF_1RC0LB_0LG0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17764_02 : ~halts (TM_from_str "1RB0LB_0LC1RF_1LG1LD_1LE---_1LA1LB_0RA1LG_0RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LF_1RG1RD_1RE---_1RA1RB_0LA1RG_0LB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17764_03 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD0RE_0LE0LA_0LG0RF_0RA---_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RD_1RD0LE_0RE0RA_0RG0LF_0LA---_1LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B C [0] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17764_04 : ~halts (TM_from_str "1RB0LB_0RC0RA_0LD1RG_1RE1RF_0LF---_0LA1LF_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LA_0RD1LG_1LE1LF_0RF---_0RA1RF_0RB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17764_05 : ~halts (TM_from_str "1RB0LB_0RC0RA_0RD0LE_1LE1RC_0LF1RF_1LA1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LA_0LD0RE_1RE1LC_0RF1LF_1RA1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17764_06 : ~halts (TM_from_str "1RB0LB_0RC0RA_1LD1RF_1LE0LA_0LA0RA_---1RG_1LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LA_1RD1LF_1RE0RA_0RA0LA_---1LG_1RG1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010111 d1=010011 d1a=- *)
Lemma sbc7_17764_07 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD---_1LE0LC_0LG0LF_1RC0LC_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LG_1RD---_1RE0RC_0RG0RF_1LC0RC_1LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [1] [0;1;0] [1] [0;1;0;1;1;1] [0;1;0;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010111 d1=010011 d1a=- *)
Lemma sbc7_17764_08 : ~halts (TM_from_str "1RB0LB_0RC0RG_1LD1LE_1RC0LC_---1LF_0LG0LD_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LG_1RD1RE_1LC0RC_---1RF_0RG0RD_1LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [1] [0;1;0] [1] [0;1;0;1;1;1] [0;1;0;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_17764_09 : ~halts (TM_from_str "1RB0LB_0RC1LB_0RD1LF_1LE1RC_0LB---_0LG1RF_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RB_0LD1RF_1RE1LC_0RB---_0RG1LF_1RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17764_10 : ~halts (TM_from_str "1RB0LB_0RC1LD_0RD1RC_1LE0LA_1LB0LF_---0LG_0RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RD_0LD1LC_1RE0RA_1RB0RF_---0RG_0LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_17764_11 : ~halts (TM_from_str "1RB0LB_0RC1LD_1RD1RE_1LB1LF_0LA0RF_0LA0RG_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RD_1LD1LE_1RB1RF_0RA0LF_0RA0LG_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D B [0] [1] [1;0;1] [1] [1;1;0;0;1;1] [1;1;1;0;1;1] [1;0;1;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17764_12 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD0RD_0LE1LB_0RA0LF_1LG---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD0LD_0RE1RB_0LA0RF_1RG---_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [1;0;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_17764_13 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RB_1RE1LG_1RF1LF_---0LD_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LD_1RD1LB_1LE1RG_1LF1RF_---0RD_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B G [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_17764_14 : ~halts (TM_from_str "1RB0LB_1LC---_0RF0LD_1LE0LA_1LC0RG_1RE0LC_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_0LF0RD_1RE0RA_1RC0LG_1LE0RC_0LA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.
