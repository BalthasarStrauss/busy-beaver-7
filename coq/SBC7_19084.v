(* SBC7_19084.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19084) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19084_00 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1RE_0LE0RA_1RF0LF_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19084_01 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0LF_1RE0RD_0LA0LF_1LG0RB_0LE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19084_02 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0LG_0RE1LA_1LF1RC_0LC0RD_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19084_03 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0LG_0RE1LA_1LF1RC_0LC0RD_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19084_04 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0RA_0RE1LC_1LF1RD_0LG0LF_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1LD0LA_0LE1RC_1RF1LD_0RG0RF_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19084_05 : ~halts (TM_from_str "1RB0RF_0RC---_1RD1LE_1LC0RG_1LF1LA_0LD0LE_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1LD1RE_1RC0LG_1RF1RA_0RD0RE_1LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19084_06 : ~halts (TM_from_str "1RB0RF_0RC---_1RD1LE_1LC0RG_1LF1LA_0LD0LE_1RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1LD1RE_1RC0LG_1RF1RA_0RD0RE_1LD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19084_07 : ~halts (TM_from_str "1RB0RF_0RC---_1RD1RG_1RE0RD_0LA0LF_1LG0RB_0LE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19084_08 : ~halts (TM_from_str "1RB0RF_0RC---_1RD1RG_1RE0RD_0LA0LF_1LG0RB_0LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19084_09 : ~halts (TM_from_str "1RB0RF_0RC0LA_1LD1RE_0LE0RF_1RB1LD_0RG0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19084_10 : ~halts (TM_from_str "1RB0RF_0RC0LA_1LD1RE_0LE1RF_1RB1LD_0RG0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19084_11 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD1RE_0LE---_1RF0LB_0RC1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19084_12 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD1RE_0LE0RA_1RF0LB_0RC0LG_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19084_13 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD1RE_0LE0RA_1RF0LB_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=111010 d1=110110 d1a=- *)
Lemma sbc7_19084_14 : ~halts (TM_from_str "1RB0RF_0RC0LC_1LD0LE_1LB---_0RF1LG_1RA0LF_0RG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C C A [0] [0] [1;1;0] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.
