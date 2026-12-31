(* SBC7_17943.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17943) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17943_00 : ~halts (TM_from_str "1RB0LB_1LA0LC_0LE0LD_0RE---_1RF1LG_0RG0LB_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0RC_0RE0RD_0LE---_1LF1RG_0LG0RB_1RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_17943_01 : ~halts (TM_from_str "1RB0LB_1LC---_0LF0LD_1LE0LA_1LC0RF_0RG1RG_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_0RF0RD_1RE0RA_1RC0LF_0LG1LG_1LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_17943_02 : ~halts (TM_from_str "1RB0LB_1LC---_0RC1LD_0LE1RF_1RF1LG_0RG1LA_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_0LC1RD_0RE1LF_1LF1RG_0LG1RA_1RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17943_03 : ~halts (TM_from_str "1RB0LB_1LC---_1LG1LD_1RE0LE_0LA0RF_0RC0RD_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_1RG1RD_1LE0RE_0RA0LF_0LC0LD_1LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17943_04 : ~halts (TM_from_str "1RB0LB_1LC0LB_1RE0LD_1LB1RF_1LA0RD_0LF0RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RB_1LE0RD_1RB1LF_1RA0LD_0RF0LG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_17943_05 : ~halts (TM_from_str "1RB0LB_1LC0LG_1LG1RD_---1LE_1RC0RF_0LE1RG_1RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RG_1RG1LD_---1RE_1LC0LF_0RE1LG_1LE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F A B [0] [1] [1;1;0] [1] [0;0;0;1;1;1] [1;0;0;1;1;1] [1;1;0;1;1;0] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_17943_06 : ~halts (TM_from_str "1RB0LB_1LC0LG_1RE0LD_1LB1RF_1LA0RD_0LF0RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RG_1LE0RD_1RB1LF_1RA0LD_0RF0LC_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17943_07 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LD1LC_1RE0LB_0RF1LE_---1RG_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_0RD1RC_1LE0RB_0LF1RE_---1LG_0RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17943_08 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LD1LC_1RE0LB_0RF1LF_---1RG_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_0RD1RC_1LE0RB_0LF1RF_---1LG_0RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17943_09 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LD1LC_1RE0LB_0RF1RA_---0RG_0RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_0RD1RC_1LE0RB_0LF1LA_---0LG_0LC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_17943_10 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LE1LD_0LE0LG_1RF1LB_0RB1LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_0RE1RD_0RE0RG_1LF1RB_0LB1RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17943_11 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LF1RA_1RE1LC_0LF0RG_1LD0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_0RF1LA_1LE1RC_0RF0LG_1RD0RF_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_17943_12 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA1LC_1RF1RE_0LF0RE_1LG0RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA1RC_1LF1LE_0RF0LE_1RG0LD_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_17943_13 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LE0LD_1LE---_1RF1RG_1LC0RB_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RE0RD_1RE---_1LF1LG_1RC0LB_0RG1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17943_14 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LF0LD_1LA---_1LC1RG_1RB0LE_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RF0RD_1RA---_1RC1LG_1LB0RE_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C A [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
