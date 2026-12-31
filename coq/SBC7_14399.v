(* SBC7_14399.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14399) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14399_00 : ~halts (TM_from_str "1RB0LG_1LC0RF_---0LD_0RE0LA_1LA0RG_0LA1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14399_01 : ~halts (TM_from_str "1RB0LG_1LC0RF_---0LD_0RE1LF_1LA0RG_0LA0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_---0RD_0LE1RF_1RA0LG_0RA0LE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14399_02 : ~halts (TM_from_str "1RB0LG_1LC0RF_---0LD_1LE1RB_1RE1RA_1RG0RA_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14399_03 : ~halts (TM_from_str "1RB0LG_1LC0RF_---0LD_1LE1RB_1RE1RA_1RG0RD_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14399_04 : ~halts (TM_from_str "1RB0LG_1LC0RF_---1LD_1LE0LB_1LA0RF_0RA1LA_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_---1RD_1RE0RB_1RA0LF_0LA1RA_0RE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14399_05 : ~halts (TM_from_str "1RB0LG_1LC0RF_---1LD_1LE0LB_1LA1LA_0RA1LA_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_---1RD_1RE0RB_1RA1RA_0LA1RA_0RE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14399_06 : ~halts (TM_from_str "1RB0LG_1LC0RF_---1LD_1LE0LB_1LA1RD_0RA1LA_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_---1RD_1RE0RB_1RA1LD_0LA1RA_0RE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14399_07 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LD0LD_0RE1LF_1LA0RC_0LA0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_0RD0RD_0LE1RF_1RA0LC_0RA0LE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14399_08 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LE0LD_0RB1LA_1RD1LB_0LE1RD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_0RE0RD_0LB1RA_1LD1RB_0RE1LD_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B E C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_14399_09 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LE0LD_0RB1LA_1RD1LB_0LE1RD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_0RE0RD_0LB1RA_1LD1RB_0RE1LD_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F B D [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14399_10 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LE0RD_1LA1LC_0RD1LF_0LA0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_0RE0LD_1RA1RC_0LD1RF_0RA0LC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14399_11 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RA0LD_0LE---_0LF1RF_1RG0LB_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C F [0] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14399_12 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RA0LD_0LE---_1LF0RC_0RG0LB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_0LA0RD_0RE---_1RF0LC_0LG0RB_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14399_13 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RA0LD_0LE---_1RD1LF_0RG0LB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_0LA0RD_0RE---_1LD1RF_0LG0RB_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_14399_14 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RA0LD_0LE0LF_1RC0LC_1RD1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [0] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.
