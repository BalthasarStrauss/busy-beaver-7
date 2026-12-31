(* SBC7_15655.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15655) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15655_00 : ~halts (TM_from_str "1RB1LC_1RC0RA_0RD0LF_0LE0RG_0LF1RA_1RE1LF_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15655_01 : ~halts (TM_from_str "1RB1LC_1RC0RA_0RD0LF_0LE1RG_0LF1RA_1RE1LF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15655_02 : ~halts (TM_from_str "1RB1LC_1RC0RA_0RD0LF_1RE0RG_0LC1RA_1RE1LF_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15655_03 : ~halts (TM_from_str "1RB1LC_1RC0RA_0RD0LF_1RE1RG_0LC1RA_1RE1LF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15655_04 : ~halts (TM_from_str "1RB1LC_1RC0RA_1LB1RD_1RE0RC_1RF0LG_1LE---_1RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15655_05 : ~halts (TM_from_str "1RB1LC_1RC0RA_1LD0RD_0LE1LB_0LB0LF_0RC0LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LA_1RD0LD_0RE1RB_0RB0RF_0LC0RG_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D E G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15655_06 : ~halts (TM_from_str "1RB1LC_1RC0RA_1LD0RD_0LE1LB_0LB0LF_0RC1LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LA_1RD0LD_0RE1RB_0RB0RF_0LC1RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D E G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15655_07 : ~halts (TM_from_str "1RB1LC_1RC0RA_1LD0RD_0LE1LB_0LB0LF_0RC1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LA_1RD0LD_0RE1RB_0RB0RF_0LC1RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D E G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15655_08 : ~halts (TM_from_str "1RB1LC_1RC0RA_1LD0RG_0RF1RE_1LB0RF_0RC0LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=1 *)
Lemma sbc7_15655_09 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD0LF_1RF0LE_1LA0LC_0RB1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15655_10 : ~halts (TM_from_str "1RB1LC_1RC0RC_0LD1LD_0RG0LE_0LA0RF_1LA---_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LC_0RD1RD_0LG0RE_0RA0LF_1RA---_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15655_11 : ~halts (TM_from_str "1RB1LC_1RC0RD_0RD0LD_1LE1RF_0LF---_0RG1LG_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15655_12 : ~halts (TM_from_str "1RB1LC_1RC0RD_1LA0LC_1RC1RE_---0RF_1RD0RG_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15655_13 : ~halts (TM_from_str "1RB1LC_1RC0RD_1LD0RB_1RC0LE_1LF1LC_0RA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LD_1RD0LB_1LC0RE_1RF1RC_0LA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15655_14 : ~halts (TM_from_str "1RB1LC_1RC0RE_0LD1LC_1LA0RC_0RF0RB_1RD1RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E D [1] [0] [0;1;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.
