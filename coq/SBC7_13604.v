(* SBC7_13604.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13604) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13604_00 : ~halts (TM_from_str "1RB0LD_0LC0LA_0RF0RD_0LE0LG_1RC1LF_1LD0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0RA_0LF0LD_0RE0RG_1LC1RF_1RD0LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13604_01 : ~halts (TM_from_str "1RB0LD_0LC0LA_0RF1RD_0RE0RG_1LF1RC_0LA0RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13604_02 : ~halts (TM_from_str "1RB0LD_0LC0LA_1LD0RD_0LE0LG_1RF1LC_0RC---_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0RA_1RD0LD_0RE0RG_1LF1RC_0LC---_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13604_03 : ~halts (TM_from_str "1RB0LD_0LC0LA_1LD0RD_0LE1LG_1RF1LC_0RC1RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0RA_1RD0LD_0RE1RG_1LF1RC_0LC1LB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13604_04 : ~halts (TM_from_str "1RB0LD_0LC0LA_1LG0RD_0LE1LF_1RF1LC_0RC---_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0RA_1RG0LD_0RE1RF_1LF1RC_0LC---_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13604_05 : ~halts (TM_from_str "1RB0LD_0LC0LA_1LG1RD_0RE0LC_0RF---_1LB0RB_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0RA_1RG1LD_0LE0RC_0LF---_1RB0LB_0LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13604_06 : ~halts (TM_from_str "1RB0LD_0LC0LA_1LG1RD_0RE0LC_0RF---_1LB0RB_1RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0RA_1RG1LD_0LE0RC_0LF---_1RB0LB_1LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13604_07 : ~halts (TM_from_str "1RB0LD_0LC0LA_1RC0RD_1LB0RE_1RF1LC_1RD1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_13604_08 : ~halts (TM_from_str "1RB0LD_0LC0LC_0LF0RD_1RE---_1LB0RA_1LG1LC_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0RC_0RF0LD_1LE---_1RB0LA_1RG1RC_1LE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13604_09 : ~halts (TM_from_str "1RB0LD_0LC0LC_0RG1RD_0RE1RF_1LF1RC_0LA---_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13604_10 : ~halts (TM_from_str "1RB0LD_0LC0LC_1LD1RD_1RE0RB_0RF1LG_0RC0RE_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13604_11 : ~halts (TM_from_str "1RB0LD_0LC0LD_0RF1RD_0RE1RG_1LF1RC_0LA0RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13604_12 : ~halts (TM_from_str "1RB0LD_0LC0LD_1LD0RC_0LE0RE_1RA1LF_0LA1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0RD_1RD0LC_0RE0LE_1LA1RF_0RA1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13604_13 : ~halts (TM_from_str "1RB0LD_0LC0LE_1RE1LD_1LB0RF_0RD---_0LC1RG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0RE_1LE1RD_1RB0LF_0LD---_0RC1LG_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_13604_14 : ~halts (TM_from_str "1RB0LD_0LC0LE_1RE1LD_1LB0RF_0RD---_0LC1RG_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0RE_1LE1RD_1RB0LF_0LD---_0RC1LG_0LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F D E [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.
