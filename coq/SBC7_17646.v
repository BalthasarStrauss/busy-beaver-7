(* SBC7_17646.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17646) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17646_00 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1LB_1LE1LB_0LB---_1LC1RG_0RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD1RB_1RE1RB_0RB---_1RC1LG_0LF1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F D A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17646_01 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LB_1LE0LG_1RB0LC_1RB0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RB_1RE0RG_1LB0RC_1LB0LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17646_02 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LE_1RA---_0LC1LB_0RG1RD_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD0RE_1LA---_0RC1RB_0LG1LD_1RE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C A [1] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17646_03 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LE_1RA---_0LC1LB_0RG1RD_1LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD0RE_1LA---_0RC1RB_0LG1LD_1RF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C A [1] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17646_04 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD---_1LE0LF_0LF0LA_0RA0RE_1RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_0RD---_1RE0RF_0RF0RA_0LA0LE_1LE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17646_05 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD---_1LE1RB_0LF0LA_0RA0RA_1RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_0RD---_1RE1LB_0RF0RA_0LA0LA_1LE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17646_06 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD---_1LE1RB_1LF0LA_0RD0RD_1RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_0RD---_1RE1LB_1RF0RA_0LD0LD_1LE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [0] [1;0;0] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17646_07 : ~halts (TM_from_str "1RB0LC_1LA1LC_0LD1LF_1RE0LB_0RF---_1RG1RD_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RC_0RD1RF_1LE0RB_0LF---_1LG1LD_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17646_08 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB1LG_---0RE_1LF1RE_1LC1RD_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB1RG_---0LE_1RF1LE_1RC1LD_0LG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17646_09 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB1LG_0LA1RE_0RA0RF_0LE1RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB1RG_0RA1LE_0LA0LF_0RE1LF_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17646_10 : ~halts (TM_from_str "1RB0LC_1LA1LD_1RD1LF_1RE0RE_1LC1RB_---0LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RD_1LD1RF_1LE0LE_1RC1LB_---0RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17646_11 : ~halts (TM_from_str "1RB0LC_1LA1LF_0LD0RE_1RA1LD_0LB1RG_---1LC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RF_0RD0LE_1LA1RD_0RB1LG_---1RC_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17646_12 : ~halts (TM_from_str "1RB0LC_1LA1LF_0LD0RE_1RA1LD_0LB1RG_1LC0RB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RF_0RD0LE_1LA1RD_0RB1LG_1RC0LB_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111 d1=101 d1a=101 *)
Lemma sbc7_17646_13 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RA1LG_1LE1RA_1LC0RF_---0RD_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LD_1LA1RG_1RE1LA_1RC0LF_---0LD_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F G [1] [0] [1] [0] [1;1;1] [1;0;1] [1;1;1] [1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_17646_14 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LG_1RB1LF_0RD0RD_0LE0LB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD0RG_1LB1RF_0LD0LD_0RE0RB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F C [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.
