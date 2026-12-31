(* SBC7_17407.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17407) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17407_00 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1LF_1LE0RA_1LC0RG_1RB0LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA1RF_1RE0LA_1RC0LG_1LB0RD_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [0] [1] [0;1;1;1] [0;1;1;0] [0;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_17407_01 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RD_0LA0RA_1LF1RC_1LA0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LD_1RD1LD_0RA0LA_1RF1LC_1RA0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G E [1] [0] [0;1] [0] [1;0;0;0] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17407_02 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD0RF_0LA0LD_1RA1LC_0LE0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD0LF_0RA0RD_1LA1RC_0RE0LG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17407_03 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RA_1LA---_1LF0RA_0LG1LD_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0LA_1RA---_1RF0LA_0RG1RD_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D E [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17407_04 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD---_1LA0LF_1LD0RG_0LA0RF_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD---_1RA0RF_1RD0LG_0RA0LF_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17407_05 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD---_1LA0LF_1LD1LD_0LA0RG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD---_1RA0RF_1RD1RD_0RA0LG_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17407_06 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0RC_1LA0LF_1LD1LF_0LA1RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0LC_1RA0RF_1RD1RF_0RA1LB_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17407_07 : ~halts (TM_from_str "1RB0LE_0RC1LA_0RD0RA_1LA0LA_1LF1LG_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RA_0LD0LA_1RA0RA_1RF1RG_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17407_08 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD1LC_1LE0RB_0LF0RB_1LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RA_1LD1RC_1RE0LB_0RF0LB_1RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17407_09 : ~halts (TM_from_str "1RB0LE_0RC1LC_1LD1RF_0LA0LA_1LA1LC_0RD1LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RC_1RD1LF_0RA0RA_1RA1RC_0LD1RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E A [0] [0] [1;0;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17407_10 : ~halts (TM_from_str "1RB0LE_0RC1LF_0RD0LA_1LE1LB_0LF---_0RA0LG_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_0LD0RA_1RE1RB_0RF---_0LA0RG_1RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_17407_11 : ~halts (TM_from_str "1RB0LE_0RC1LF_0RD1LC_0LE0LA_1RD1RF_1LB1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RF_0LD1RC_0RE0RA_1LD1LF_1RB1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F D [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17407_12 : ~halts (TM_from_str "1RB0LE_0RC1RB_0RD---_1LE1LA_0LF0RA_0LG0LF_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_0LD---_1RE1RA_0RF0LA_0RG0RF_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17407_13 : ~halts (TM_from_str "1RB0LE_0RC1RB_0RD---_1LE1LG_0LF0RC_0LG0LF_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_0LD---_1RE1RG_0RF0LC_0RG0RF_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_17407_14 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD1RE_1LA0LE_0LF0RA_0RA1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD1LE_1RA0RE_0RF0LA_0LA1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F A [0] [0] [1;0;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [1;0;1;0] 15000%N. Qed.
