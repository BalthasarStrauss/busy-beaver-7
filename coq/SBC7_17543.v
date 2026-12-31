(* SBC7_17543.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17543) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_17543_00 : ~halts (TM_from_str "1RB0LE_1RC0RC_0LD1RG_1LF1LE_1LA0LD_1RB0RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LC_0RD1LG_1RF1RE_1RA0RD_1LB0LC_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [1] [0] [1] [0] [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17543_01 : ~halts (TM_from_str "1RB0LE_1RC0RC_0RD1LA_1LD1LA_1LC1LF_0LG0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LC_0LD1RA_1RD1RA_1RC1RF_0RG0LA_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17543_02 : ~halts (TM_from_str "1RB0LE_1RC0RD_0RD1LD_1LE1RB_1LC1LF_1LA0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_0LD1RD_1RE1LB_1RC1RF_1RA0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C A [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=00010 d1=01110 d1a=011 *)
Lemma sbc7_17543_03 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD1LG_0RA1LA_0LF0LC_1LA0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD1RG_0LA1RA_0RF0RC_1RA0LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [0] [0] [0] [0;0;0;1;0] [0;1;1;1;0] [0;1;1;1;0] [0;1;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17543_04 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RC_1LF1LE_0LG0LD_0RA---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1LC_1RF1RE_0RG0RD_0LA---_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17543_05 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD---_1LA0LF_1LD1LD_0LA0LG_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD---_1RA0RF_1RD1RD_0RA0RG_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=011 d1a=01 *)
Lemma sbc7_17543_06 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0LG_1LA1LC_0LD1LF_---0LA_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0RG_1RA1RC_0RD1RF_---0RA_0LA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1] [1] [0;0;1] [0;1;1] [1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17543_07 : ~halts (TM_from_str "1RB0LE_1RC1LD_1LD0RF_0RB0LA_1LA0LG_1RB---_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_1RD0LF_0LB0RA_1RA0RG_1LB---_0RD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17543_08 : ~halts (TM_from_str "1RB0LE_1RC1LF_0LD0RG_0LF0RE_1LA0LD_1RB0LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0RD0LG_0RF0LE_1RA0RD_1LB0RA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17543_09 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD0LA_1LE0RE_0LB1RC_1LE0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD0RA_1RE0LE_0RB1LC_1RE0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17543_10 : ~halts (TM_from_str "1RB0LE_1RC1RC_0LD1RF_---1LA_1LB0LC_0RG1RC_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LC_0RD1LF_---1RA_1RB0RC_0LG1LC_1RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17543_11 : ~halts (TM_from_str "1RB0LF_0LC---_0LF1RD_0RE0LF_0LF1RC_1LG0RA_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC---_0RF1LD_0LE0RF_0RF1LC_1RG0LA_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_17543_12 : ~halts (TM_from_str "1RB0LF_0LC0LG_0RD0RB_1RE1LB_1LA1RC_1LD0LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RG_0LD0LB_1LE1RB_1RA1LC_1RD0RA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17543_13 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LE1RD_0RB1LE_0LA1LF_1LG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LA_1RE1LD_0LB1RE_0RA1RF_1RG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=8 qL=0 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17543_14 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA0RB_0RE1LB_1LF0RC_0LG---_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA0LB_0LE1RB_1RF0LC_0RG---_1RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 8%nat E G C [0] [0] [0;1;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.
