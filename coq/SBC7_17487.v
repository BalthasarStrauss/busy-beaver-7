(* SBC7_17487.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17487) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17487_00 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD0RA_1LA0LF_1LD1LD_0LA0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LC_1LD0LA_1RA0RF_1RD1RD_0RA0RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17487_01 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0LG_1LE1LD_1RB0LC_---0RA_0RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0RG_1RE1RD_1LB0RC_---0LA_0LC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17487_02 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_0RD0LA_1LA0LG_0LC---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LA_0LD0RA_1RA0RG_0RC---_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17487_03 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD---_1LA0LG_1LD0RF_0LE0RA_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD---_1RA0RG_1RD0LF_0RE0LA_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17487_04 : ~halts (TM_from_str "1RB0LE_1RC1LD_1LD0RF_0RD0LA_1LA0LG_1RB---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RD_1RD0LF_0LD0RA_1RA0RG_1LB---_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17487_05 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0RA_1LB1LA_0RF---_1RC1LG_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_1RD0LA_1RB1RA_0LF---_1LC1RG_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G D [0] [1] [1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=110010 d1=100010 d1a=1 *)
Lemma sbc7_17487_06 : ~halts (TM_from_str "1RB0LE_1RC1RB_0RD1RA_1RE1RG_1LA0LF_1RE1LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LB_0LD1LA_1LE1LG_1RA0RF_1LE1RE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E A [0] [0] [1] [0] [1;1;0;0;1;0] [1;0;0;0;1;0] [1;0;1;1;1;0] [1] [1;1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17487_07 : ~halts (TM_from_str "1RB0LE_1RC1RC_0LD1RF_---1LA_1LB0LC_0RG1LA_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LC_0RD1LF_---1RA_1RB0RC_0LG1RA_1RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17487_08 : ~halts (TM_from_str "1RB0LF_0LC0LE_0RD0RB_1RE1LB_1LA1RC_1LD0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RE_0LD0LB_1LE1RB_1RA1LC_1RD0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17487_09 : ~halts (TM_from_str "1RB0LF_0LC0LE_0RD0RD_1RE1LB_1LA1RC_1LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RE_0LD0LD_1LE1RB_1RA1LC_1RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17487_10 : ~halts (TM_from_str "1RB0LF_0LC0LG_0RG0LD_0RE1LB_1LF1RC_1RA1LD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RG_0LG0RD_0LE1RB_1RF1LC_1LA1RD_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D B [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17487_11 : ~halts (TM_from_str "1RB0LF_0LC0LG_1LD0RD_1RE0LA_1RC1LG_1LG---_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RG_1RD0LD_1LE0RA_1LC1RG_1RG---_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A B [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17487_12 : ~halts (TM_from_str "1RB0LF_0LC0LG_1LF0RD_1RE1LB_1LA0RD_0RE---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RG_1RF0LD_1LE1RB_1RA0LD_0LE---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_17487_13 : ~halts (TM_from_str "1RB0LF_0LC0RC_0RA1RD_1LE0RA_1LA1LE_0LE0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LC_0LA1LD_1RE0LA_1RA1RE_0RE0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_17487_14 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA1LC_0RA1RE_1LC0RA_0LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA1RC_0LA1LE_1RC0LA_0RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C A [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
