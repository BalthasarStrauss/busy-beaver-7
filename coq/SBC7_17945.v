(* SBC7_17945.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17945) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17945_00 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LA0LD_0RE0LF_1RC1RG_1LA---_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RA0RD_0LE0RF_1LC1LG_1RA---_1RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17945_01 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LE0LD_1LE---_1RF1RG_1LC0RB_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RE0RD_1RE---_1LF1LG_1RC0LB_1LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17945_02 : ~halts (TM_from_str "1RB0LB_1LC1LF_1LA1RD_---0LE_0RF0LC_0RG1RG_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RF_1RA1LD_---0RE_0LF0RC_0LG1LG_1RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17945_03 : ~halts (TM_from_str "1RB0LB_1LC1LF_1LA1RD_---0LE_0RF0LC_1LG1RG_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RF_1RA1LD_---0RE_0LF0RC_1RG1LG_1RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17945_04 : ~halts (TM_from_str "1RB0LB_1LC1LG_1RE0LD_1LB1RF_1LA0RD_0LF0RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RG_1LE0RD_1RB1LF_1RA0LD_0RF0LC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_17945_05 : ~halts (TM_from_str "1RB0LB_1LC1LG_1RE0LD_1LB1RF_1LB0RD_0LF0RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RG_1LE0RD_1RB1LF_1RB0LD_0RF0LC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G D [1] [1] [0;1] [1] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_17945_06 : ~halts (TM_from_str "1RB0LB_1LC1RD_0LE0LD_0RB0LG_1RF1LB_0RB1LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LD_0RE0RD_0LB0RG_1LF1RB_0LB1RA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17945_07 : ~halts (TM_from_str "1RB0LB_1LC1RD_1RA0RD_0RF0LE_1LF0LG_1LB0RB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LD_1LA0LD_0LF0RE_1RF0RG_1RB0LB_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17945_08 : ~halts (TM_from_str "1RB0LB_1LC1RD_1RA0RD_0RF0LE_1LF1LG_1LB0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LD_1LA0LD_0LF0RE_1RF1RG_1RB0LB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17945_09 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LD1LC_1RA0LG_0RF---_0RD0LF_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LE_1RD1RC_1LA0RG_0LF---_0LD0RF_0RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17945_10 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE0LD_1LB1RF_1LA0RD_0LF0RC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LG_1LE0RD_1RB1LF_1RA0LD_0RF0LC_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17945_11 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LB0LG_1LC1LE_0RF0LA_0LA0RB_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RD_1RB0RG_1RC1RE_0LF0RA_0RA0LB_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_17945_12 : ~halts (TM_from_str "1RB0LB_1RC0RF_1LD1LA_1RG1LE_1LF0RB_0LD0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LF_1RD1RA_1LG1RE_1RF0LB_0RD0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17945_13 : ~halts (TM_from_str "1RB0LB_1RC1LD_0RD---_0LE0RG_1RF1LE_1LA0LA_0LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RD_0LD---_0RE0LG_1LF1RE_1RA0RA_0RF1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17945_14 : ~halts (TM_from_str "1RB0LB_1RC1LD_0RD0LE_1LE0RF_0LB0LA_0LB0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RD_0LD0RE_1RE0LF_0RB0RA_0RB0LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
