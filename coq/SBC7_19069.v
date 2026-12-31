(* SBC7_19069.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19069) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_19069_00 : ~halts (TM_from_str "1RB0RF_0LB0RC_1RD0LG_0LE0RA_1LC1LE_1LD---_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB0LC_1LD0RG_0RE0LA_1RC1RE_1RD---_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E C [0] [0] [1;0] [0] [0;1;1;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_19069_01 : ~halts (TM_from_str "1RB0RF_0LB0RC_1RD0LG_0LE0RA_1LC1LE_1LG---_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB0LC_1LD0RG_0RE0LA_1RC1RE_1RG---_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E C [0] [0] [1;0] [0] [0;1;1;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_19069_02 : ~halts (TM_from_str "1RB0RF_0LB0RC_1RD0LG_0LE0RA_1LC1LE_1LG---_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB0LC_1LD0RG_0RE0LA_1RC1RE_1RG---_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E C [0] [0] [1;0] [0] [0;1;1;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19069_03 : ~halts (TM_from_str "1RB0RF_0LB1LC_1LD1RE_0LE0RA_1RF0LF_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19069_04 : ~halts (TM_from_str "1RB0RF_0LB1RC_0LD---_1LG1RE_1RF0LF_0RD0RC_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19069_05 : ~halts (TM_from_str "1RB0RF_0LB1RC_0RD---_1LE1RF_0LF1RA_1RB0LG_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_19069_06 : ~halts (TM_from_str "1RB0RF_0LB1RC_1LD1RA_1LE0LE_1LF1LG_1RC0LA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB1LC_1RD1LA_1RE0RE_1RF1RG_1LC0RA_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [1;1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19069_07 : ~halts (TM_from_str "1RB0RF_0LB1RC_1RD0RA_1LD0LE_0LF1LE_1RG1RC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19069_08 : ~halts (TM_from_str "1RB0RF_0LB1RC_1RD0RA_1LD0LE_0LF1LE_1RG1RC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19069_09 : ~halts (TM_from_str "1RB0RF_0LC---_---1LD_0LE0RA_1RF0LF_0RG1RB_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19069_10 : ~halts (TM_from_str "1RB0RF_0LC---_0LA1LD_1LE0RC_1RA0LG_1LB0RD_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_0RA1RD_1RE0LC_1LA0RG_1RB0LD_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=011110 d1=011111 d1a=- *)
Lemma sbc7_19069_11 : ~halts (TM_from_str "1RB0RF_0LC---_0LA1LD_1RE1LB_1LE1RC_0RG0RE_0LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_0RA1RD_1LE1RB_1RE1LC_0LG0LE_0RD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A C [1] [0] [0;1;0] [0] [0;1;1;1;1;0] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19069_12 : ~halts (TM_from_str "1RB0RF_0LC---_0LD1LC_1RE0LA_1RE1RA_1RG0RE_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19069_13 : ~halts (TM_from_str "1RB0RF_0LC---_0LD1LC_1RE0LA_1RE1RA_1RG0RE_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19069_14 : ~halts (TM_from_str "1RB0RF_0LC---_0LE1LD_0LE0RA_1RF0LF_0RG1RB_1LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
