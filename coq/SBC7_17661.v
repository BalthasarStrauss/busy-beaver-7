(* SBC7_17661.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17661) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=101111 d1=111111 d1a=111 *)
Lemma sbc7_17661_00 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD1RG_1RE1LA_1LF1RB_1LD1LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_0RD1LG_1LE1RA_1RF1LB_1RD1RF_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A F A [1] [1] [1;0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_17661_01 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD0RF_0LA0LA_1LF---_0LG0LC_0RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD0LF_0RA0RA_1RF---_0RG0RC_0LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D F [0] [1] [0;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17661_02 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD0RF_0LA0LG_1RA1LC_0LE1LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD0LF_0RA0RG_1LA1RC_0RE1RB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17661_03 : ~halts (TM_from_str "1RB0LE_0RC0RG_0RD0LA_1LD1RE_0LF1LC_1LA0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_0LD0RA_1RD1LE_0RF1RC_1RA0LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A C [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17661_04 : ~halts (TM_from_str "1RB0LE_0RC0RG_0RD0LA_1LD1RE_1LF1LC_1LA1LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_0LD0RA_1RD1LE_1RF1RC_1RA1RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A C [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17661_05 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RD_0LE1LF_1RA0LD_1LA0LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0LD_0RE1RF_1LA0RD_1RA0RA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E A [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17661_06 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1LF_0LA0LD_1RA1LC_0RB---_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD1RF_0RA0RD_1LA1RC_0LB---_0RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17661_07 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD---_1LA0LF_1LD1LD_0LA1LA_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD---_1RA0RF_1RD1RD_0RA1RA_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17661_08 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0RA_1LA0LB_1LF1LG_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0LA_1RA0RB_1RF1RG_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17661_09 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0RA_1LA0LF_1LD1LF_0LA1RB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0LA_1RA0RF_1RD1RF_0RA1LB_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17661_10 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1LF_1LA0LE_1LC0RA_0LD---_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD1RF_1RA0RE_1RC0LA_0RD---_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C A [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17661_11 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1LC_1LA0RB_0LF1LG_1LB0LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RA_1LD1RC_1RA0LB_0RF1RG_1RB0RE_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17661_12 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1LC_1LE0RB_0LG1LF_0RD---_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RA_1LD1RC_1RE0LB_0RG1RF_0LD---_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17661_13 : ~halts (TM_from_str "1RB0LE_0RC1LD_0LD0RG_1LE1RD_1LF1LA_0LA0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RD_0RD0LG_1RE1LD_1RF1RA_0RA0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1000 d1a=- *)
Lemma sbc7_17661_14 : ~halts (TM_from_str "1RB0LE_0RC1LD_0RD1RG_0LE0LA_1LF0LB_1LB---_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RD_0LD1LG_0RE0RA_1RF0RB_1RB---_0LA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
