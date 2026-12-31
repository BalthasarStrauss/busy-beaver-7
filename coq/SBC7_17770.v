(* SBC7_17770.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17770) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17770_00 : ~halts (TM_from_str "1RB0LC_1LA1LE_1LD1RF_0RB---_1LB0LF_0RG0RG_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_1RD1LF_0LB---_1RB0RF_0LG0LG_1LA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G B A [0] [1] [1;0;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=- *)
Lemma sbc7_17770_01 : ~halts (TM_from_str "1RB0LC_1LA1LE_1RD0RG_0RB1RD_1LB1LF_1RC0LB_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_1LD0LG_0LB1LD_1RB1RF_1LC0RB_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D E B [1] [1] [1] [1] [0;1;1] [1;1;1] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17770_02 : ~halts (TM_from_str "1RB0LC_1LA1LF_0LD0RE_1RA0LB_0LF1RG_1LA1LC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RF_0RD0LE_1LA0RB_0RF1LG_1RA1RC_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17770_03 : ~halts (TM_from_str "1RB0LC_1LA1LF_0LD0RE_1RA0LF_0LB1RG_0RE1LC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RF_0RD0LE_1LA0RF_0RB1LG_0LE1RC_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17770_04 : ~halts (TM_from_str "1RB0LC_1LA1LF_0LD0RE_1RA0LF_0LF1RG_1LA1LC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RF_0RD0LE_1LA0RF_0RF1LG_1RA1RC_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17770_05 : ~halts (TM_from_str "1RB0LC_1LA1LF_0LD0RE_1RA1LD_0LF1RG_1LA1LC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RF_0RD0LE_1LA1RD_0RF1LG_1RA1RC_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17770_06 : ~halts (TM_from_str "1RB0LC_1LA1LF_0LD0RE_1RA1RE_0LB1RG_1RA1LC_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RF_0RD0LE_1LA1LE_0RB1LG_1LA1RC_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17770_07 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD1LF_1LB0LB_0RF1LD_1RD0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD1RF_1RB0RB_0LF1RD_1LD0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17770_08 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LC_1RB1LF_1LB0RD_0LE0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD0RC_1LB1RF_1RB0LD_0RE0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17770_09 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LG_1RB1LF_0RD0RD_0LE0LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD0RG_1LB1RF_0LD0LD_0RE0RB_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17770_10 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LG_1LB0LA_1RB1LF_0LD0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD1RG_1RB0RA_1LB1RF_0RD0LG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E G A [1] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17770_11 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD1LE_0LE1LG_0RA---_0RD0RG_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD1RE_0RE1RG_0LA---_0LD0LG_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17770_12 : ~halts (TM_from_str "1RB0LC_1LC0LE_0RA1LD_0LC1LF_1RC1RE_0LA0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RE_0LA1RD_0RC1RF_1LC1LE_0RA0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17770_13 : ~halts (TM_from_str "1RB0LC_1LC0RA_0LD0LD_1LE0LF_0RF0LG_0RF1LA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0RD0RD_1RE0RF_0LF0RG_0LF1RA_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17770_14 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RB0LD_1LE1RA_0LF0LG_1RC1LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0LB0RD_1RE1LA_0RF0RG_1LC1RB_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
