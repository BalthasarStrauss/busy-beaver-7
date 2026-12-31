(* SBC7_17959.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17959) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17959_00 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LE0LD_0RE---_1RF1LB_0RB0LA_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LG_0RE0RD_0LE---_1LF1RB_0LB0RA_0RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17959_01 : ~halts (TM_from_str "1RB0LC_1LC1LE_0RE1LD_0LB0LA_0RG0LF_1RC---_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RE_0LE1RD_0RB0RA_0LG0RF_1LC---_1RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17959_02 : ~halts (TM_from_str "1RB0LC_1LC1LF_0LE0RD_0RG1LB_1RF0LB_1RA---_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RF_0RE0LD_0LG1RB_1LF0RB_1LA---_1LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17959_03 : ~halts (TM_from_str "1RB0LC_1LC1LF_0LE0RD_0RG1LB_1RF0LB_1RA---_1RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RF_0RE0LD_0LG1RB_1LF0RB_1LA---_1LF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17959_04 : ~halts (TM_from_str "1RB0LC_1LC1LF_0LE1RD_0RB0LA_1RD1LB_0RG---_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RF_0RE1LD_0LB0RA_1LD1RB_0LG---_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17959_05 : ~halts (TM_from_str "1RB0LC_1LC1LG_0LE1RD_0RB0LA_1RF1LB_0LC0RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RG_0RE1LD_0LB0RA_1LF1RB_0RC0LC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17959_06 : ~halts (TM_from_str "1RB0LC_1LC1LG_0LE1RD_0RB0LA_1RF1LB_0RB0RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RG_0RE1LD_0LB0RA_1LF1RB_0LB0LC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17959_07 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LF1LD_0RB---_0RG0LA_1RE1LG_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RF1RD_0LB---_0LG0RA_1LE1RG_1RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17959_08 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LE1LD_1LE0LB_1LA0RG_0LE1RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RE1RD_1RE0RB_1RA0LG_0RE1LF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A B [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17959_09 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LE1LD_1LE0LF_1LA0RG_0LE1RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_0RE1RD_1RE0RF_1RA0LG_0RE1LF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A F [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17959_10 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LD0LC_1RE0LB_1LA0RB_0LF0RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LF_1RD0RC_1LE0RB_1RA0LB_0RF0LG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17959_11 : ~halts (TM_from_str "1RB0LC_1LC1RG_1LE0LD_1LE---_1RF0LB_1LA0RB_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LG_1RE0RD_1RE---_1LF0RB_1RA0LB_0RG0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17959_12 : ~halts (TM_from_str "1RB0LC_1LC1RG_1LE1LD_0RA---_1RF0LB_1LA0RB_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LG_1RE1RD_0LA---_1LF0RB_1RA0LB_0RG0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_17959_13 : ~halts (TM_from_str "1RB0LC_1LC1RG_1LE1RD_---1LA_1RF0LB_1LC0RB_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LG_1RE1LD_---1RA_1LF0RB_1RC0LB_0RG0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17959_14 : ~halts (TM_from_str "1RB0LC_1RC---_0LD0LF_1RG1LE_1LC0RC_0RD---_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC---_0RD0RF_1LG1RE_1RC0LC_0LD---_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
