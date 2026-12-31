(* SBC7_17883.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17883) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17883_00 : ~halts (TM_from_str "1RB0RC_0RC---_0RD1RA_1LD1LE_0LF1RG_0LG0LD_1RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_0LD1LA_1RD1RE_0RF1LG_0RG0RD_1LG1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17883_01 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1LA_0LE0RA_1LG1LF_0LB---_1RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD1RA_0RE0LA_1RG1RF_0RB---_1LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17883_02 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1RB_0LE0RA_1LG1LF_0LB---_1RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD1LB_0RE0LA_1RG1RF_0RB---_1LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17883_03 : ~halts (TM_from_str "1RB0RC_0RC0LD_1RD1LG_1LE1RB_0LF0LE_1LC1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RD_1LD1RG_1RE1LB_0RF0RE_1RC1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E D [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17883_04 : ~halts (TM_from_str "1RB0RC_0RC0LE_1RD0LD_1LE0LF_1LC1LF_0RB1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RE_1LD0RD_1RE0RF_1RC1RF_0LB1LG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17883_05 : ~halts (TM_from_str "1RB0RC_0RC0LE_1RD0LF_1LB0RA_1LC0LE_1LE0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RE_1LD0RF_1RB0LA_1RC0RE_1RE0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1000 d1a=- *)
Lemma sbc7_17883_06 : ~halts (TM_from_str "1RB0RC_0RC0LE_1RD0RE_1LE1LG_0LF0LE_1RG1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RE_1LD0LE_1RE1RG_0RF0RE_1LG1RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [1;0;0;1] [1;0;0;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_17883_07 : ~halts (TM_from_str "1RB0RC_0RC0LE_1RD1LF_1RE0RF_0LC1RG_0LA0LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RE_1LD1RF_1LE0LF_0RC1LG_0RA0RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C B [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17883_08 : ~halts (TM_from_str "1RB0RC_0RC0RA_0LD0LG_1LE0LF_1RB1LC_1LE0RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LA_0RD0RG_1RE0RF_1LB1RC_1RE0LE_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_17883_09 : ~halts (TM_from_str "1RB0RC_0RC0RF_1LD1LE_1RE0LG_1LA1LC_1LG1RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0LF_1RD1RE_1LE0RG_1RA1RC_1RG1LB_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B B C [1] [0] [0;1;0;1] [0] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_17883_10 : ~halts (TM_from_str "1RB0RC_0RC1LC_1LD0RF_0LE0LG_1RA1LB_0LE0LD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RC_1RD0LF_0RE0RG_1LA1RB_0RE0RD_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17883_11 : ~halts (TM_from_str "1RB0RC_0RC1LC_1LD1RA_1LB1LE_1LF0LG_0RE0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RC_1RD1LA_1RB1RE_1RF0RG_0LE0RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17883_12 : ~halts (TM_from_str "1RB0RC_0RC1LC_1LD1RA_1LB1LE_1LF0LG_1LB0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RC_1RD1LA_1RB1RE_1RF0RG_1RB0RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17883_13 : ~halts (TM_from_str "1RB0RC_0RC1LC_1LD1RA_1LB1LE_1LF0LG_1RA0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RC_1RD1LA_1RB1RE_1RF0RG_1LA0RD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17883_14 : ~halts (TM_from_str "1RB0RC_0RC1LC_1LD1RA_1LB1LE_1LF0LG_1RB0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1RC_1RD1LA_1RB1RE_1RF0RG_1LB0RD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.
