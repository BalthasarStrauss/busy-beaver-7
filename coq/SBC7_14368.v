(* SBC7_14368.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14368) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14368_00 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD0RD_0LE0RB_1RB1LA_0LE---_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD0LD_0RE0LB_1LB1RA_0RE---_1RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14368_01 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD0RD_0LE1RB_1RB1LC_0LE1LA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD0LD_0RE1LB_1LB1RC_0RE1RA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14368_02 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD0RF_0LE---_1RB1LA_0LE0RB_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD0LF_0RE---_1LB1RA_0RE0LB_1RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14368_03 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD1LG_1LE0RB_---1RD_0LC0RA_1LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14368_04 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD1RE_0LE---_0RF0LB_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14368_05 : ~halts (TM_from_str "1RB0LG_0RC1RF_1RD---_0LE0RG_0LB1RE_1LA1RC_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14368_06 : ~halts (TM_from_str "1RB0LG_0RC1RF_1RD0LB_0RE0RB_1LF1RA_0LA---_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14368_07 : ~halts (TM_from_str "1RB0LG_0RC1RF_1RD1RD_0RE0RB_1LF1RA_0LA---_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14368_08 : ~halts (TM_from_str "1RB0LG_0RC1RF_1RD1RG_0RE0RB_1LF1RA_0LA---_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14368_09 : ~halts (TM_from_str "1RB0LG_0RC1RG_0LD0RG_1LE---_0LF1LE_1RG0RC_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14368_10 : ~halts (TM_from_str "1RB0LG_0RC1RG_0RD0LA_0RE0LA_1LE0LF_1LB0LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LG_0LD0RA_0LE0RA_1RE0RF_1RB0RA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14368_11 : ~halts (TM_from_str "1RB0LG_0RC1RG_0RD0LA_0RE1LB_1LE0LF_1LB0LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LG_0LD0RA_0LE1RB_1RE0RF_1RB0RA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_14368_12 : ~halts (TM_from_str "1RB0LG_0RC1RG_0RD0LF_1RE1LB_0RF1RA_0LG---_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E C [1] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14368_13 : ~halts (TM_from_str "1RB0LG_0RC1RG_0RD0RC_1LE1LA_0LF---_0LA0LB_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14368_14 : ~halts (TM_from_str "1RB0LG_0RC1RG_0RD1LC_0RE0LA_1LE0LF_1LB0LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LG_0LD1RC_0LE0RA_1RE0RF_1RB0RA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.
