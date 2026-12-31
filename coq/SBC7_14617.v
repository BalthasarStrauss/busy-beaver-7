(* SBC7_14617.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14617) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14617_00 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RA1RD_1RE0LA_1LB---_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14617_01 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RE1LD_1LB0RB_0RD0LG_1RG---_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RF_1LE1RD_1RB0LB_0LD0RG_1LG---_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14617_02 : ~halts (TM_from_str "1RB0RC_0LC0LF_1RE1LD_1LB1LC_0RD0LA_0RA0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RF_1LE1RD_1RB1RC_0LD0RA_0LA0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14617_03 : ~halts (TM_from_str "1RB0RC_0LC0LG_0RD1LC_1LF1RE_1RF0LB_0LA1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_14617_04 : ~halts (TM_from_str "1RB0RC_0LC0LG_1RA0RD_0RE---_1LF1RA_0LC1LD_0LF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E A [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14617_05 : ~halts (TM_from_str "1RB0RC_0LC0LG_1RD0LD_0RE1RF_1LB1LF_1RA---_1RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14617_06 : ~halts (TM_from_str "1RB0RC_0LC0LG_1RD0RD_1RE1RA_0RF---_1LA1LC_0LD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14617_07 : ~halts (TM_from_str "1RB0RC_0LC0LG_1RD0RD_1RE1RA_0RF---_1LG1LC_0LD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14617_08 : ~halts (TM_from_str "1RB0RC_0LC0LG_1RE1LD_1LB1LF_0RD0LA_1RE---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RG_1LE1RD_1RB1RF_0LD0RA_1LE---_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14617_09 : ~halts (TM_from_str "1RB0RC_0LC0LG_1RF0LD_1LE0RC_1LB0RA_1RE---_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RG_1LF0RD_1RE0LC_1RB0LA_1LE---_0RG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G B [1] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14617_10 : ~halts (TM_from_str "1RB0RC_0LC0LG_1RF0LD_1LE0RC_1LB0RA_1RE---_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RG_1LF0RD_1RE0LC_1RB0LA_1LE---_0RG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G B [1] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14617_11 : ~halts (TM_from_str "1RB0RC_0LC0LG_1RF0LD_1LE1LF_1LB0RA_1RE---_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RG_1LF0RD_1RE1RF_1RB0LA_1LE---_0RG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G B [1] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14617_12 : ~halts (TM_from_str "1RB0RC_0LC0LG_1RF0LD_1LE1LF_1LB0RA_1RE---_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RG_1LF0RD_1RE1RF_1RB0LA_1LE---_0RG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G B [1] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14617_13 : ~halts (TM_from_str "1RB0RC_0LC0RA_---1RD_0RE0RA_1RF0LG_0LE1RA_1LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14617_14 : ~halts (TM_from_str "1RB0RC_0LC0RA_0RF0LD_0LE---_1RC1LB_1LG0RG_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LA_0LF0RD_0RE---_1LC1RB_1RG0LG_0RE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
