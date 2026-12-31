(* SBC7_14094.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14094) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14094_00 : ~halts (TM_from_str "1RB0LE_1RC1RD_1RD---_1LA1RF_0LA1RD_0RC0RG_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14094_01 : ~halts (TM_from_str "1RB0LE_1RC1RD_1RD---_1LA1RF_0LA1RD_0RC0RG_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14094_02 : ~halts (TM_from_str "1RB0LE_1RC1RD_1RD0RB_1LA1RF_0LA1RD_1RG0RC_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_14094_03 : ~halts (TM_from_str "1RB0LE_1RC1RD_1RD0RC_0LE0RA_0LB1RF_1LG0LA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [1;0;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_14094_04 : ~halts (TM_from_str "1RB0LE_1RC1RE_0LC1RD_1LA1RF_1LD1LA_---1RG_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=- *)
Lemma sbc7_14094_05 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD---_1RF1LA_1LD0RA_0RD0LG_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D F [0] [0] [0] [0] [1;0] [1;1] [0;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14094_06 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD0RB_1LF0LE_1LD0RC_0LG1RA_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_14094_07 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1LE_1LG0RA_1LF0LD_1LA1LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD1RE_1RG0LA_1RF0RD_1RA1RF_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14094_08 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1LF_0LF0LB_0LC0LG_0LA0RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD1RF_0RF0RB_0RC0RG_0RA0LF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14094_09 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1LF_0LF0LB_0LC1LG_0LA0RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD1RF_0RF0RB_0RC1RG_0RA0LF_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14094_10 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1LF_0LF0LB_0LC1RB_0LA0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD1RF_0RF0RB_0RC1LB_0RA0LG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14094_11 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1LF_0LG0LB_0LC0RF_0LA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD1RF_0RG0RB_0RC0LF_0RA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14094_12 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1LF_0LG0LB_0LC0RG_0LA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD1RF_0RG0RB_0RC0LG_0RA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14094_13 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1LF_0LG0LB_0LC1LA_0LA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD1RF_0RG0RB_0RC1RA_0RA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14094_14 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1LF_0LG0LB_0LC1RB_0LA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD1RF_0RG0RB_0RC1LB_0RA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
