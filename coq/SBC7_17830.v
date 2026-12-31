(* SBC7_17830.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17830) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_17830_00 : ~halts (TM_from_str "1RB0LD_1LC1LE_---1LD_1LA1LF_1RG1RF_1LD0LB_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RE_---1RD_1RA1RF_1LG1LF_1RD0RB_1LD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F D [0] [1] [1;0;1] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_17830_01 : ~halts (TM_from_str "1RB0LD_1LC1LF_---0RD_1LA1LE_1LD0LB_1RG1RE_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RF_---0LD_1RA1RE_1RD0RB_1LG1LE_1LD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E D [0] [1] [1;0;1] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_17830_02 : ~halts (TM_from_str "1RB0LD_1LC1RE_---1LD_1LA1LG_0LF1RF_1LD0RG_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LE_---1RD_1RA1RG_0RF1LF_1RD0LG_1LB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G D [1] [1] [1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001011 d1=101011 d1a=1 *)
Lemma sbc7_17830_03 : ~halts (TM_from_str "1RB0LD_1LC1RE_---1LD_1LE0RE_0RF0LG_1RB1LA_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LE_---1RD_1RE0LE_0LF0RG_1LB1RA_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [1] [0;1;1] [1] [0;0;1;0;1;1] [1;0;1;0;1;1] [0;1;1;0;1;1] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17830_04 : ~halts (TM_from_str "1RB0LD_1LC1RG_0LA0RD_1LF1RE_1LA1RB_1LC0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LG_0RA0LD_1RF1LE_1RA1LB_1RC0RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17830_05 : ~halts (TM_from_str "1RB0LD_1LC1RG_0RF1LD_1LE1LF_0LB0LD_---0RA_0LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LG_0LF1RD_1RE1RF_0RB0RD_---0LA_0RF1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=110 d1=010 d1a=- *)
Lemma sbc7_17830_06 : ~halts (TM_from_str "1RB0LD_1LC1RG_1LF0RA_1LE1LC_0LC1LD_0RC---_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LG_1RF0LA_1RE1RC_0RC1RD_0LC---_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A C D [1] [1] [1] [1] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17830_07 : ~halts (TM_from_str "1RB0LD_1RC---_1LA0RE_1LF1LE_1RC1LB_0RC0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RA0LE_1RF1RE_1LC1RB_0LC0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17830_08 : ~halts (TM_from_str "1RB0LD_1RC---_1LC1RD_0LF1LE_0RG0LF_0RA1LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RC1LD_0RF1RE_0LG0RF_0LA1RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17830_09 : ~halts (TM_from_str "1RB0LD_1RC0LA_0LD0RC_1RA1LE_1LF1LA_1LB0LG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RA_0RD0LC_1LA1RE_1RF1RA_1RB0RG_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [1] [0] [1] [0] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17830_10 : ~halts (TM_from_str "1RB0LD_1RC0LA_0LD0RC_1RA1LE_1LF1LA_1LB1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RA_0RD0LC_1LA1RE_1RF1RA_1RB1RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [1] [0] [1] [0] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17830_11 : ~halts (TM_from_str "1RB0LD_1RC0LE_0LA0LA_1LA0RE_0RF1LG_1RD---_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RE_0RA0RA_1RA0LE_0LF1RG_1LD---_0RC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D D G [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=110 d1=010 d1a=- *)
Lemma sbc7_17830_12 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LD1RA_0LG0RB_1LF1LD_1LC1LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RE_1RD1LA_0RG0LB_1RF1RD_1RC1RE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D E [1] [1] [1] [1] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17830_13 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA1RB_1RA1LE_1LB0LG_---0RB_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA1LB_1LA1RE_1RB0RG_---0LB_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17830_14 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA1RB_1RG1LE_1LB0LG_---0RB_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA1LB_1LG1RE_1RB0RG_---0LB_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.
