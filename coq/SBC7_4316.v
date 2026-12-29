(* SBC7_4316.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4316) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4316_00 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RD0LD_0LE0RF_1LA1RE_1RC0RA_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4316_01 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RD0LD_0LE0RF_1LA1RE_1RC1RB_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4316_02 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RD1LB_0RE0RD_1RA1RC_---1LA_0RE1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4316_03 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RD1LB_0RE0RD_1RA1RC_---1LA_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_4316_04 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RD1LB_0RE0RG_1LB1RC_---0LA_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_4316_05 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RD1LB_0RE0RG_1RA1RC_---1LA_0RE1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4316_06 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RE1LD_1LB0RB_0LB---_0RD0LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1LE1RD_1RB0LB_0RB---_0LD0RA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4316_07 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RE1LD_1LB0RB_0LB---_0RD1LA_0RG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1LE1RD_1RB0LB_0RB---_0LD1RA_0LG0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4316_08 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RE1LD_1LB0RB_0LE1RF_0RD0LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1LE1RD_1RB0LB_0RE1LF_0LD0RA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4316_09 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RE1LD_1LB0RB_0RD---_0RD0LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1LE1RD_1RB0LB_0LD---_0LD0RA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4316_10 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RE1LD_1LB0RB_0RD0LB_0LA0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1LE1RD_1RB0LB_0LD0RB_0RA0RE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4316_11 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RE1LD_1LB0RB_0RD0RG_0LE0LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1LE1RD_1RB0LB_0LD0LG_0RE0RA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4316_12 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RE1LD_1LB1RE_0RD0LB_1LA0LE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1LE1RD_1RB1LE_0LD0RB_1RA0RE_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_4316_13 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RF1LD_1LE0RB_0LC1LB_0RD1LA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1LF1RD_1RE0LB_0RC1RB_0LD1RA_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_4316_14 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RF1LD_1LE0RB_0RE1LB_0RD1LA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LF_1LF1RD_1RE0LB_0LE1RB_0LD1RA_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
