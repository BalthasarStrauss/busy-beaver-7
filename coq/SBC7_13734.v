(* SBC7_13734.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13734) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13734_00 : ~halts (TM_from_str "1RB0LD_1LC1LE_1RA1LD_1LE1LF_0LC0RE_0LB1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RE_1LA1RD_1RE1RF_0RC0LE_0RB1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [1] [0] [1] [0;0;1] [1;1;1] [0;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13734_01 : ~halts (TM_from_str "1RB0LD_1LC1LE_1RA1LD_1LE1LF_0LC0RE_0LB1LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RE_1LA1RD_1RE1RF_0RC0LE_0RB1RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [1] [0] [1] [0;0;1] [1;1;1] [0;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13734_02 : ~halts (TM_from_str "1RB0LD_1LC1LE_1RG1LD_1LA1LG_0LF1RE_---0RA_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RE_1LG1RD_1RA1RG_0RF1LE_---0LA_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13734_03 : ~halts (TM_from_str "1RB0LD_1LC1LF_---0LD_1LE0RA_1LA0LG_0LD1RF_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RF_---0RD_1RE0LA_1RA0RG_0RD1LF_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13734_04 : ~halts (TM_from_str "1RB0LD_1LC1LF_---0LD_1LE0RA_1LA0LG_0LD1RF_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RF_---0RD_1RE0LA_1RA0RG_0RD1LF_0RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13734_05 : ~halts (TM_from_str "1RB0LD_1LC1LF_---1LD_1LE1LF_1LA0RA_0RF1RG_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RF_---1RD_1RE1RF_1RA0LA_0LF1LG_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=01011 d1=10111 d1a=101 *)
Lemma sbc7_13734_06 : ~halts (TM_from_str "1RB0LD_1LC1LF_0LE0LD_1LB1LD_1LA0LA_1RG0RF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RF_0RE0RD_1RB1RD_1RA0RA_1LG0LF_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [0;0;1;0] [1] [0;1;0;1;1] [1;0;1;1;1] [0;0;1;0;0] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13734_07 : ~halts (TM_from_str "1RB0LD_1LC1LF_0LE0RD_0RC0RB_1LF---_1RG0LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RF_0RE0LD_0LC0LB_1RF---_1LG0RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13734_08 : ~halts (TM_from_str "1RB0LD_1LC1LF_0RA0LD_1LE---_1RF0LF_0LC0RG_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RF_0LA0RD_1RE---_1LF0RF_0RC0LG_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13734_09 : ~halts (TM_from_str "1RB0LD_1LC1LF_0RD1LD_1LE0RA_1LA1LC_---1RG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RF_0LD1RD_1RE0LA_1RA1RC_---1LG_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13734_10 : ~halts (TM_from_str "1RB0LD_1LC1LF_0RE1LD_1LE1LC_1LA0RA_---1RG_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RF_0LE1RD_1RE1RC_1RA0LA_---1LG_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13734_11 : ~halts (TM_from_str "1RB0LD_1LC1LF_1LA0RA_0LE0RF_1RF0LF_0RG1RA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_13734_12 : ~halts (TM_from_str "1RB0LD_1LC1LF_1LA0RD_0LC1LE_1LB0RA_1LG1RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RF_1RA0LD_0RC1RE_1RB0LA_1RG1LF_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_13734_13 : ~halts (TM_from_str "1RB0LD_1LC1LF_1LE0LD_1LB0RG_1RB1RD_1RC1RF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [1] [1] [1;0] [1] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_13734_14 : ~halts (TM_from_str "1RB0LD_1LC1LF_1LE0LD_1LB0RG_1RF1RD_1RC1RF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [1] [1] [1;0] [1] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.
