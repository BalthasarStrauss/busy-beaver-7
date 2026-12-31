(* SBC7_17972.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17972) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_17972_00 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA1LC_1LG1RE_0LE0RF_1RB---_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA1RC_1RG1LE_0RE0LF_1LB---_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A G [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17972_01 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA1LD_0LE0RF_0RB0LG_1RB1LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA1RD_0RE0LF_0LB0RG_1LB1RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17972_02 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA1LD_0LE0RF_0RB0LG_1RB1LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA1RD_0RE0LF_0LB0RG_1LB1RF_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17972_03 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA1LD_0LE0RF_0RB1LG_1RB1LA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA1RD_0RE0LF_0LB1RG_1LB1RA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17972_04 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LA1LD_0LE0RF_0RB1LG_1RB1LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RA1RD_0RE0LF_0LB1RG_1LB1RF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17972_05 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LF1LD_0LE0RF_1RC0LG_1RB1LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RF1RD_0RE0LF_1LC0RG_1LB1RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17972_06 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LF1LD_0LE0RF_1RC0LG_1RB1LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RF1RD_0RE0LF_1LC0RG_1LB1RA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17972_07 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LF1LD_0LE0RF_1RC1LG_1RB1LA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RF1RD_0RE0LF_1LC1RG_1LB1RA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17972_08 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LF1LD_0LE0RG_0RC1LF_1LA---_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RF1RD_0RE0LG_0LC1RF_1RA---_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17972_09 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LF1LD_0LE0RG_0RC1LF_1LA---_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LD_1RF1RD_0RE0LG_0LC1RF_1RA---_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17972_10 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LF1RA_0RB0LE_0LF0LG_1RD1LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_0RF1LA_0LB0RE_0RF0RG_1LD1RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17972_11 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RA0LD_1LE0RA_1LA0LG_0LC0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0LA0RD_1RE0LA_1RA0RG_0RC0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17972_12 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RD0LD_1LE0RA_1LA0LG_1RB1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0LD0RD_1RE0LA_1RA0RG_1LB1RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17972_13 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RD1LD_1LE0RA_1LA1LC_---1RG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0LD1RD_1RE0LA_1RA1RC_---1LG_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17972_14 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RE1LD_1LE1LC_1LA0RA_---1RG_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0LE1RD_1RE1RC_1RA0LA_---1LG_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
