(* SBC7_14403.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14403) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14403_00 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LA1RD_---1LE_0RB0LC_1RB1LE_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RA1LD_---1RE_0LB0RC_1LB1RE_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14403_01 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LA1RD_---1LE_0RB0LC_1RB1LE_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RA1LD_---1RE_0LB0RC_1LB1RE_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14403_02 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LD0LC_1RE1RA_0LD0RA_0RE0LC_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14403_03 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LD0LD_1LE1LA_1LF0LA_0RB1LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RD0RD_1RE1RA_1RF0RA_0LB1RA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14403_04 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LD0LD_1LE1LE_1LF0LA_0RB1LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RD0RD_1RE1RE_1RF0RA_0LB1RA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14403_05 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LD0LD_1LE1LF_1LF0LA_0RB1LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RD0RD_1RE1RF_1RF0RA_0LB1RA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14403_06 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE0LD_0LC0RA_1RB0LA_0RA1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RE0RD_0RC0LA_1LB0RA_0LA1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14403_07 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE1LD_1RC0LD_1RB1LA_---0RE_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RE1RD_1LC0RD_1LB1RA_---0LE_0RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [0;1] [0] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14403_08 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE1LD_1RC0LD_1RB1LA_---0RE_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RE1RD_1LC0RD_1LB1RA_---0LE_1LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [0;1] [0] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_14403_09 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LF0LD_0LE---_1LA0RA_0RG1LD_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RF0RD_0RE---_1RA0LA_0LG1RD_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A F [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_14403_10 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LF0LD_0LE---_1LA0RG_0RG1LD_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RF0RD_0RE---_1RA0LG_0LG1RD_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A F [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_14403_11 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LF0LD_0LE---_1LA1LF_0RG1LD_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RF0RD_0RE---_1RA1RF_0LG1RD_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A F [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14403_12 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RA0LD_0LE1RB_1RC0LB_1RG0RA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14403_13 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RA0LD_0LE1RB_1RC0LB_1RG0RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14403_14 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RB0LD_0RE0LA_1LA0RG_0LC1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
