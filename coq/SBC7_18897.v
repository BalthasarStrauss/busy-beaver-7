(* SBC7_18897.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18897) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18897_00 : ~halts (TM_from_str "1RB0RC_0LC1RF_0LF1RD_1LC1LE_0RC0LD_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18897_01 : ~halts (TM_from_str "1RB0RC_0LC1RF_0LF1RD_1LD0LE_1LC1RB_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18897_02 : ~halts (TM_from_str "1RB0RC_0LC1RF_0LF1RD_1LD0LE_1LC1RD_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18897_03 : ~halts (TM_from_str "1RB0RC_0LC1RF_0LF1RD_1LE1RD_0LF0LD_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18897_04 : ~halts (TM_from_str "1RB0RC_0LC1RF_1RB1RD_1LE1RB_0LF0LD_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18897_05 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RD1LB_1RE1LF_1LB1LF_---0RB_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18897_06 : ~halts (TM_from_str "1RB0RC_0RC---_0LD0LF_1LE0RG_0RG1LF_1LC1LA_1RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_0RD0RF_1RE0LG_0LG1RF_1RC1RA_1LD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18897_07 : ~halts (TM_from_str "1RB0RC_0RC---_0LD0LF_1LE0RG_1RD1LF_1LC1LA_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_0RD0RF_1RE0LG_1LD1RF_1RC1RA_1LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18897_08 : ~halts (TM_from_str "1RB0RC_0RC---_0LD0LF_1LE0RG_1RD1LF_1LC1LA_1RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_0RD0RF_1RE0LG_1LD1RF_1RC1RA_1LD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18897_09 : ~halts (TM_from_str "1RB0RC_0RC---_0LD0RE_1RE0LG_0RF1LA_1LC1RD_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18897_10 : ~halts (TM_from_str "1RB0RC_0RC---_0LD0RE_1RE0LG_0RF1LA_1LC1RD_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18897_11 : ~halts (TM_from_str "1RB0RC_0RC---_0LD0RG_1LE1RF_0LF0LF_1RG0LA_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18897_12 : ~halts (TM_from_str "1RB0RC_0RC---_0LD0RG_1LE1RF_0LF0RA_1RG0LA_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18897_13 : ~halts (TM_from_str "1RB0RC_0RC---_0LD1RF_1LE1RB_0LA1LC_1RG0RD_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18897_14 : ~halts (TM_from_str "1RB0RC_0RC---_0LD1RG_0RE1LF_1LF0RB_0LG1RA_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.
