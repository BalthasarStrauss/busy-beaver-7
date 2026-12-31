(* SBC7_19358.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19358) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_19358_00 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0LD_0RE---_1LC0RF_1RG1RE_1LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA0RD_0LE---_1RC0LF_1LG1LE_1RG1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B D [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_19358_01 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0LD_0RE0LG_1LC1LE_0RF1RD_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA0RD_0LE0RG_1RC1RE_0LF1LD_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_19358_02 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0LD_0RE0RF_1LC1LE_1RG1RD_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA0RD_0LE0LF_1RC1RE_1LG1LD_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_19358_03 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0LD_0RE0RF_1LC1LE_1RG1RD_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA0RD_0LE0LF_1RC1RE_1LG1LD_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_19358_04 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA0LD_0RE1LG_1LC1LE_0RF1RD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA0RD_0LE1RG_1RC1RE_0LF1LD_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19358_05 : ~halts (TM_from_str "1RB1LB_0LC0RF_1RD0LD_0RE1RF_1LB1RC_0LA0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19358_06 : ~halts (TM_from_str "1RB1LB_0LC0RF_1RD0LD_0RE1RG_1LF1RC_0LC0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19358_07 : ~halts (TM_from_str "1RB1LB_0LC0RF_1RD0LD_0RE1RG_1LF1RC_0RA0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19358_08 : ~halts (TM_from_str "1RB1LB_0LC0RF_1RF0LD_0RE1LB_1LB1RG_0RE---_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19358_09 : ~halts (TM_from_str "1RB1LB_0LC0RG_0LF0RD_1RE---_1LE0RA_1LA0LC_1RD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LG_0RF0LD_1LE---_1RE0LA_1RA0RC_1LD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=110110 d1a=1 *)
Lemma sbc7_19358_10 : ~halts (TM_from_str "1RB1LB_0LC0RG_0RE1RD_1LE---_1LF0LD_0LG0LA_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0LG_0LE1LD_1RE---_1RF0RD_0RG0RA_1LF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19358_11 : ~halts (TM_from_str "1RB1LB_0LC0RG_1RD0LD_0RE1LB_1LB1RF_0RB0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19358_12 : ~halts (TM_from_str "1RB1LB_0LC0RG_1RD0LD_0RE1LF_1LB1RC_0RA0RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19358_13 : ~halts (TM_from_str "1RB1LB_0LC0RG_1RD0LD_0RE1LF_1LF1RC_0RA0RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19358_14 : ~halts (TM_from_str "1RB1LB_0LC0RG_1RD0LD_0RE1RF_1LB1RC_0LA---_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
