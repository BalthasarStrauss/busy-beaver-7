(* SBC7_14721.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14721) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14721_00 : ~halts (TM_from_str "1RB0RD_0LC0RB_1RE1LD_0LE1LB_1RF0LG_1LA1LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LB_1LE1RD_0RE1RB_1LF0RG_1RA1RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14721_01 : ~halts (TM_from_str "1RB0RD_0LC0RC_0RC1LD_1LE0LG_1LF0LB_1RA1LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LC_0LC1RD_1RE0RG_1RF0RB_1LA1RC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E C [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14721_02 : ~halts (TM_from_str "1RB0RD_0LC0RC_0RC1LD_1LE0LG_1LF0LB_1RA1LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LC_0LC1RD_1RE0RG_1RF0RB_1LA1RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E C [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14721_03 : ~halts (TM_from_str "1RB0RD_0LC0RC_0RF1LD_1LE0LC_1LF0LB_1RA1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LC_0LF1RD_1RE0RC_1RF0RB_1LA1RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E C [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14721_04 : ~halts (TM_from_str "1RB0RD_0LC0RC_0RF1LD_1LE0LC_1LF0LB_1RA1RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LC_0LF1RD_1RE0RC_1RF0RB_1LA1LG_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E C [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14721_05 : ~halts (TM_from_str "1RB0RD_0LC0RC_0RF1LD_1LE0LG_1LF0LB_1RA1LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LC_0LF1RD_1RE0RG_1RF0RB_1LA1RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E C [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14721_06 : ~halts (TM_from_str "1RB0RD_0LC0RC_0RG0RD_0LE---_1RF0LF_0RG0LC_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14721_07 : ~halts (TM_from_str "1RB0RD_0LC0RD_0RF0LD_0LE1LG_1RC1LB_1LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LD_0LF0RD_0RE1RG_1LC1RB_1RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14721_08 : ~halts (TM_from_str "1RB0RD_0LC0RD_1RD0RB_1RE1RG_1LF0LE_1RA1LE_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14721_09 : ~halts (TM_from_str "1RB0RD_0LC0RE_0LG1LD_0RB---_1RF1LB_1LB0RA_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LE_0RG1RD_0LB---_1LF1RB_1RB0LA_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14721_10 : ~halts (TM_from_str "1RB0RD_0LC0RE_0RE0LD_1LA0LF_1LD0RG_1LB---_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LE_0LE0RD_1RA0RF_1RD0LG_1RB---_1RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14721_11 : ~halts (TM_from_str "1RB0RD_0LC0RE_0RE0LD_1LA0LG_1LF0RF_1LA0RD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LE_0LE0RD_1RA0RG_1RF0LF_1RA0LD_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14721_12 : ~halts (TM_from_str "1RB0RD_0LC0RE_0RE0LD_1LA0LG_1LF0RF_1LA0RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LE_0LE0RD_1RA0RG_1RF0LF_1RA0LF_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14721_13 : ~halts (TM_from_str "1RB0RD_0LC0RE_0RE0LD_1LA0LG_1LF0RF_1LA1RC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LE_0LE0RD_1RA0RG_1RF0LF_1RA1LC_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14721_14 : ~halts (TM_from_str "1RB0RD_0LC0RE_0RF0LD_0RE0RG_1LB1RC_1LA1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
