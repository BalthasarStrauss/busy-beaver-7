(* SBC7_17364.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17364) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_17364_00 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD0RG_1LE1LG_1LB1LF_0LB---_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RG_1LD0LG_1RE1RG_1RB1RF_0RB---_0RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G G E [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17364_01 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD0RA_1LD1LA_1LG0LF_---1LA_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD0LA_1RD1RA_1RG0RF_---1RA_0RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17364_02 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD0RA_1LA0LB_1LF1LG_0LA0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD0LA_1RA0RB_1RF1RG_0RA0RF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17364_03 : ~halts (TM_from_str "1RB0LE_0RC1RD_0LD0RG_1LE1RD_1LF1LA_0LA0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LD_0RD0LG_1RE1LD_1RF1RA_0RA0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_17364_04 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LD1LF_0LA1RF_0LB1LC_0RD0LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LD_1RD1RF_0RA1LF_0RB1RC_0LD0RG_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C E [1] [1] [0;1;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17364_05 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1LF_1LA0LE_1LF---_0LG0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD1RF_1RA0RE_1RF---_0RG0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_17364_06 : ~halts (TM_from_str "1RB0LE_1LB1RC_1RE1LD_1LF0LC_0RB0LG_---1RA_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB1LC_1LE1RD_1RF0RC_0LB0RG_---1LA_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B F [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17364_07 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RE0LD_1LE1LG_1RB0LF_0LC1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LE0RD_1RE1RG_1LB0RF_0RC1LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17364_08 : ~halts (TM_from_str "1RB0LE_1LC0RC_0LD0LC_1RE1LF_0RA---_0LG0LA_0RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_0RD0RC_1LE1RF_0LA---_0RG0RA_0LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C A [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17364_09 : ~halts (TM_from_str "1RB0LE_1LC0RC_0RD1LA_1LD1LA_1LC1LF_1LG0RA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_0LD1RA_1RD1RA_1RC1RF_1RG0LA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E C [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_17364_10 : ~halts (TM_from_str "1RB0LE_1LC0RD_0LG1RB_1LE1RD_1LF0RC_---1LG_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_0RG1LB_1RE1LD_1RF0LC_---1RG_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A E [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17364_11 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_0RA1LA_0LC0LF_---0LG_0RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_0LA1RA_0RC0RF_---0RG_0LC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17364_12 : ~halts (TM_from_str "1RB0LE_1RC0LA_1RD0RG_1LB1LC_0LA1LF_1LB0LB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RA_1LD0LG_1RB1RC_0RA1RF_1RB0RB_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A B [1] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=00010 d1=01110 d1a=011 *)
Lemma sbc7_17364_13 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD1LG_0RA1LA_0LF0LC_1LA1LA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD1RG_0LA1RA_0RF0RC_1RA1RA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [0] [0] [0] [0;0;0;1;0] [0;1;1;1;0] [0;1;1;1;0] [0;1;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17364_14 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD---_1LD1LA_1LF1LG_0RD1LA_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_0LD---_1RD1RA_1RF1RG_0LD1RA_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.
