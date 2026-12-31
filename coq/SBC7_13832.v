(* SBC7_13832.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13832) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13832_00 : ~halts (TM_from_str "1RB0LE_0LC1LF_1RF1LD_1LE0RB_0LC1RG_0RD0LA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RF_1LF1RD_1RE0LB_0RC1LG_0LD0RA_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13832_01 : ~halts (TM_from_str "1RB0LE_0LC1LF_1RG0LD_0LE0RD_1RF1LB_1RG---_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RF_1LG0RD_0RE0LD_1LF1RB_1LG---_1RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13832_02 : ~halts (TM_from_str "1RB0LE_0LC1LG_0LA0RD_1LE0RE_0LF---_1RA1LC_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RG_0RA0LD_1RE0LE_0RF---_1LA1RC_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13832_03 : ~halts (TM_from_str "1RB0LE_0LC1LG_0LA0RD_1LE0RG_0LF---_1RA1LC_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RG_0RA0LD_1RE0LG_0RF---_1LA1RC_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13832_04 : ~halts (TM_from_str "1RB0LE_0LC1LG_0LA0RD_1LE1LA_0LF---_1RA1LC_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RG_0RA0LD_1RE1RA_0RF---_1LA1RC_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13832_05 : ~halts (TM_from_str "1RB0LE_0LC1LG_0LA0RD_1LE1LD_0LF---_1RA1LC_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RG_0RA0LD_1RE1RD_0RF---_1LA1RC_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13832_06 : ~halts (TM_from_str "1RB0LE_0LC1LG_0LA0RD_1LE1RA_0LF---_1RA1LC_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RG_0RA0LD_1RE1LA_0RF---_1LA1RC_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13832_07 : ~halts (TM_from_str "1RB0LE_0LC1LG_0RG0RD_1LE---_0LF1LC_1RA1LG_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RG_0LG0LD_1RE---_0RF1RC_1LA1RG_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13832_08 : ~halts (TM_from_str "1RB0LE_0LC1LG_1LA0RD_1RC1LB_1LF---_1LC0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RG_1RA0LD_1LC1RB_1RF---_1RC0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13832_09 : ~halts (TM_from_str "1RB0LE_0LC1LG_1LE0RD_1RC1RA_0RE1LF_1LG---_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RG_1RE0LD_1LC1LA_0LE1RF_1RG---_1LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13832_10 : ~halts (TM_from_str "1RB0LE_0LC1LG_1LE0RD_1RC1RA_1LG0LF_0RC---_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RG_1RE0LD_1LC1LA_1RG0RF_0LC---_1LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13832_11 : ~halts (TM_from_str "1RB0LE_0LC1LG_1LE0RD_1RC1RA_1LG1LF_1LG---_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RG_1RE0LD_1LC1LA_1RG1RF_1RG---_1LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13832_12 : ~halts (TM_from_str "1RB0LE_0LC1LG_1LE0RD_1RE1LB_1LF1RC_1LD0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RG_1RE0LD_1LE1RB_1RF1LC_1RD0RF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13832_13 : ~halts (TM_from_str "1RB0LE_0LC1LG_1RE1LD_1LB0RF_0LF---_0LC1RG_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RG_1LE1RD_1RB0LF_0RF---_0RC1LG_0LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13832_14 : ~halts (TM_from_str "1RB0LE_0LC1LG_1RF0LD_0LE---_1RC1LB_1LA1LG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1RG_1LF0RD_0RE---_1LC1RB_1RA1RG_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
