(* SBC7_17365.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17365) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_17365_00 : ~halts (TM_from_str "1RB0LF_0LC0LE_0RD0RD_1RE1LB_1LA1RC_1LD0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RE_0LD0LD_1LE1RB_1RA1LC_1RD0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B F [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17365_01 : ~halts (TM_from_str "1RB0LF_0LC0RE_---1LD_1LA0RG_1LF0RD_0LD1LB_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LE_---1RD_1RA0LG_1RF0LD_0RD1RB_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E D A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_17365_02 : ~halts (TM_from_str "1RB0LF_0LC1LG_1LE0RD_1RE1LB_1LA1RC_1LD0LA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RG_1RE0LD_1LE1RB_1RA1LC_1RD0RA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17365_03 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LC1LD_1LA1LG_0RA0LE_0LD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LE_1RC1RD_1RA1RG_0LA0RE_0RD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17365_04 : ~halts (TM_from_str "1RB0LF_0RC0RE_1RD---_1LE1RB_0LA0LE_1RA0LG_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LE_1LD---_1RE1LB_0RA0RE_1LA0RG_1LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17365_05 : ~halts (TM_from_str "1RB0LF_0RC1LC_1LD1RF_1LE1LG_1LB0LD_0RB0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1RC_1RD1LF_1RE1RG_1RB0RD_0LB0LA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17365_06 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RA_1LE---_---1LA_1LG0LE_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD0LA_1RE---_---1RA_1RG0RE_0RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17365_07 : ~halts (TM_from_str "1RB0LF_1LB0RC_0LA0RD_1LE0RE_0LF1LA_1LG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0LC_0RA0LD_1RE0LE_0RF1RA_1RG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17365_08 : ~halts (TM_from_str "1RB0LF_1LC0LC_0LA0RD_0RG1RE_1LA1RB_1RG1LB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RC_0RA0LD_0LG1LE_1RA1LB_1LG1RB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17365_09 : ~halts (TM_from_str "1RB0LF_1LC0LD_1LG0RD_0LA1RE_1LA1RB_1LB0RD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RD_1RG0LD_0RA1LE_1RA1LB_1RB0LD_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17365_10 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RE0LD_1LE1LE_1LA0LG_0RF1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LE0RD_1RE1RE_1RA0RG_0LF1RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17365_11 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RB0LD_1LE1LA_1LB0LG_0RB---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_1LB0RD_1RE1RA_1RB0RG_0LB---_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17365_12 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA1LB_0LD1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0RD1RA_0LA1RE_0RA1RB_0RD1RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B A D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17365_13 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LB_---0RE_1RB1LE_1LG1LC_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RB_---0LE_1LB1RE_1RG1RC_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17365_14 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LB_1RB1RE_1RB0LB_0LB0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RB_1LB1LE_1LB0RB_0RB0RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.
