(* SBC7_15858.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15858) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_15858_00 : ~halts (TM_from_str "1RB1LE_0LC1RB_1RD0RC_1LA1RF_1RA0LD_0RE0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_15858_01 : ~halts (TM_from_str "1RB1LE_0LC1RC_0RG0LD_1LE0RE_1RF1LB_---0RB_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LC_0LG0RD_1RE0LE_1LF1RB_---0LB_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_15858_02 : ~halts (TM_from_str "1RB1LE_0LC1RC_1RG0LD_1LE0RE_1RF1LB_---0RB_1LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LC_1LG0RD_1RE0LE_1LF1RB_---0LB_1RA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_15858_03 : ~halts (TM_from_str "1RB1LE_0LC1RD_---1LA_0RE0LD_1LF0RG_0LG1LB_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LD_---1RA_0LE0RD_1RF0LG_0RG1RB_1RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [0] [0] [0;1;1] [0] [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15858_04 : ~halts (TM_from_str "1RB1LE_0LC1RD_0RF1RD_0RE1LG_1LF0RB_0LA0LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LD_0LF1LD_0LE1RG_1RF0LB_0RA0RD_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_15858_05 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA0RD_1LB0RA_0LD0LF_1LE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LD_1RA0LD_1RB0LA_0RD0RF_1RE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D E F [1] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110100 d1=110110 d1a=- *)
Lemma sbc7_15858_06 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LA1LA_0RE0LD_1LB0RF_1RG1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LD_1RA1RA_0LE0RD_1RB0LF_1LG1LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;1;0] [1] [1;1;0;1;0;0] [1;1;0;1;1;0] [1;1;0;1;1;0] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110100 d1=110110 d1a=- *)
Lemma sbc7_15858_07 : ~halts (TM_from_str "1RB1LE_0LC1RD_1RB1LA_0RE0LD_1LB0RF_1RG1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LD_1LB1RA_0LE0RD_1RB0LF_1LG1LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;1;0] [1] [1;1;0;1;0;0] [1;1;0;1;1;0] [1;1;0;1;1;0] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15858_08 : ~halts (TM_from_str "1RB1LE_0LC1RD_1RB1RD_0RE1LG_1LF0RB_0LA0LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LD_1LB1LD_0LE1RG_1RF0LB_0RA0RD_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15858_09 : ~halts (TM_from_str "1RB1LE_0LC1RD_1RD0RB_0RE1LG_1LF0RB_0LA0LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LD_1LD0LB_0LE1RG_1RF0LB_0RA0RD_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15858_10 : ~halts (TM_from_str "1RB1LE_0LC1RD_1RD1RD_0RE1LG_1LF0RB_0LA0LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LD_1LD1LD_0LE1RG_1RF0LB_0RA0RD_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E A F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15858_11 : ~halts (TM_from_str "1RB1LE_0LC1RD_1RE1LA_0LA---_0RG0LF_0RG0LB_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LD_1LE1RA_0RA---_0LG0RF_0LG0RB_1RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15858_12 : ~halts (TM_from_str "1RB1LE_0LC1RE_1LF1RD_1LB1RF_0LG0RC_0LA---_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LE_1RF1LD_1RB1LF_0RG0LC_0RA---_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15858_13 : ~halts (TM_from_str "1RB1LE_0LC1RF_0LA1RD_0RE1LB_1LC0RC_0RB0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LF_0RA1LD_0LE1RB_1RC0LC_0LB0RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_15858_14 : ~halts (TM_from_str "1RB1LE_0LC1RF_0LF1LD_0LE0RB_1LB0RG_1RD0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [1] [1;0] [1] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
