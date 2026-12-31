(* SBC7_13834.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13834) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13834_00 : ~halts (TM_from_str "1RB0LE_0LC1RA_1RE1LD_1LB1LF_0RD0LG_0RG---_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LA_1LE1RD_1RB1RF_0LD0RG_0LG---_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13834_01 : ~halts (TM_from_str "1RB0LE_0LC1RB_1LA0RD_1RC1LB_1LF---_1RB0LG_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LB_1RA0LD_1LC1RB_1RF---_1LB0RG_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13834_02 : ~halts (TM_from_str "1RB0LE_0LC1RB_1LA0RD_1RC1LB_1LF---_1RB0LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LB_1RA0LD_1LC1RB_1RF---_1LB0RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13834_03 : ~halts (TM_from_str "1RB0LE_0LC1RB_1LA0RD_1RC1LB_1LF---_1RB0LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LB_1RA0LD_1LC1RB_1RF---_1LB0RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13834_04 : ~halts (TM_from_str "1RB0LE_0LC1RB_1LA0RD_1RC1LB_1LF---_1RD0LG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LB_1RA0LD_1LC1RB_1RF---_1LD0RG_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_13834_05 : ~halts (TM_from_str "1RB0LE_0LC1RB_1RE0LD_1LE0RC_0RF1LG_1LD1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LB_1LE0RD_1RE0LC_0LF1RG_1RD1LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13834_06 : ~halts (TM_from_str "1RB0LE_0LC1RC_0RA1RD_1LE---_0RC0LF_0LG1RE_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13834_07 : ~halts (TM_from_str "1RB0LE_0LC1RC_0RD1LA_1LB1LF_0LF0RA_1RC0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LC_0LD1RA_1RB1RF_0RF0LA_1LC0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13834_08 : ~halts (TM_from_str "1RB0LE_0LC1RC_1LA0RD_1RC1LB_1LF---_1RD0LG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LC_1RA0LD_1LC1RB_1RF---_1LD0RG_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13834_09 : ~halts (TM_from_str "1RB0LE_0LC1RC_1LA0RD_1RC1LB_1LF---_1RD0LG_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LC_1RA0LD_1LC1RB_1RF---_1LD0RG_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13834_10 : ~halts (TM_from_str "1RB0LE_0LC1RC_1LA0RD_1RC1LB_1LF---_1RD0LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LC_1RA0LD_1LC1RB_1RF---_1LD0RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13834_11 : ~halts (TM_from_str "1RB0LE_0LC1RC_1LA0RD_1RC1LB_1LF0LF_1LD0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LC_1RA0LD_1LC1RB_1RF0RF_1RD0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_13834_12 : ~halts (TM_from_str "1RB0LE_0LC1RC_1RB0RD_1RE---_1RF0LF_0LG0RC_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;0;1] [1] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13834_13 : ~halts (TM_from_str "1RB0LE_0LC1RC_1RD1LD_0RA0RF_1LA1RE_1RD0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13834_14 : ~halts (TM_from_str "1RB0LE_0LC1RC_1RD1LD_0RA0RF_1LA1RE_1RD1RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
