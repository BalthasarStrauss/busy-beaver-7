(* SBC7_14664.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14664) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14664_00 : ~halts (TM_from_str "1RB0RC_1LC0RC_0LE1LD_0RA---_1RF1LG_0RB0LC_0LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_0RE1RD_0LA---_1LF1RG_0LB0RC_0RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14664_01 : ~halts (TM_from_str "1RB0RC_1LC0RC_0LE1LD_0RB---_1RD1LF_0LG0RA_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_0RE1RD_0LB---_1LD1RF_0RG0LA_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14664_02 : ~halts (TM_from_str "1RB0RC_1LC0RC_0LE1LD_0RB0LG_1RD1LF_0LD0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_0RE1RD_0LB0RG_1LD1RF_0RD0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_14664_03 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RA1LD_0LE0LB_0LF0RA_1RA0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_1LA1RD_0RE0RB_0RF0LA_1LA0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B E [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_14664_04 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RE0LD_1LB0LG_0LF0RA_1LC1LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_1LE0RD_1RB0RG_0RF0LA_1RC1RE_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_14664_05 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RE0LD_1LB0RC_0LF0RA_0LG1LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_1LE0RD_1RB0LC_0RF0LA_0RG1RE_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_14664_06 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RE0LD_1LB0RC_0RF0RA_1LC1LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_1LE0RD_1RB0LC_0LF0LA_1RC1RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_14664_07 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RE0LD_1LB1LG_0LF0RA_0LB1LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_1LE0RD_1RB1RG_0RF0LA_0RB1RF_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E D B [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_14664_08 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RE0LD_1LB1LG_0LF0RA_1LC1LE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LC_1LE0RD_1RB1RG_0RF0LA_1RC1RE_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14664_09 : ~halts (TM_from_str "1RB0RC_1LC0RD_0LD1LD_1RA1LE_0LB0LF_0LG0LD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LD_0RD1RD_1LA1RE_0RB0RF_0RG0RD_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14664_10 : ~halts (TM_from_str "1RB0RC_1LC0RD_0LD1LD_1RA1RE_1RG0LF_---1LC_0LE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14664_11 : ~halts (TM_from_str "1RB0RC_1LC0RD_0LE1LD_1RA1LF_1RA---_0LB0LG_1LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LD_0RE1RD_1LA1RF_1LA---_0RB0RG_1RG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14664_12 : ~halts (TM_from_str "1RB0RC_1LC0RD_0LF1RB_0LE1LG_0RB0LC_1RB1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LD_0RF1LB_0RE1RG_0LB0RC_1LB1RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14664_13 : ~halts (TM_from_str "1RB0RC_1LC0RD_0RD0LD_1LE1RF_1LA0RC_0RE0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14664_14 : ~halts (TM_from_str "1RB0RC_1LC0RD_0RD0LD_1LE1RF_1LA1LG_0RE1RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
