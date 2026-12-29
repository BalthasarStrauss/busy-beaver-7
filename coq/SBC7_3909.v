(* SBC7_3909.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3909) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3909_00 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD0RD_1RB0LD_1LF---_1LG1LB_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD0LD_1LB0RD_1RF---_1RG1RB_0RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_3909_01 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD0RF_1LE0RB_0LA0LD_1LG1RC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD0LF_1RE0LB_0RA0RD_1RG1LC_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3909_02 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD1RB_0RE---_0LA1LF_0LG0LD_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD1LB_0LE---_0RA1RF_0RG0RD_0LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3909_03 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD1RB_0RE---_0LA1LF_0LG0LD_0RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD1LB_0LE---_0RA1RF_0RG0RD_0LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3909_04 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD1RB_0RE---_0LA1LF_0LG0LD_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD1LB_0LE---_0RA1RF_0RG0RD_1LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3909_05 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD1RB_1LC---_0LA1LF_0LG0LD_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD1LB_1RC---_0RA1RF_0RG0RD_0LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3909_06 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD1RG_1LE---_1LA0RA_0LD0LD_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD1LG_1RE---_1RA0LA_0RD0RD_0RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3909_07 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD1RG_1LE---_1LA0RA_0LD0RA_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD1LG_1RE---_1RA0LA_0RD0LA_0RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3909_08 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD1RG_1LE---_1LA0RA_0LD0RA_0LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD1LG_1RE---_1RA0LA_0RD0LA_0RF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3909_09 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD1RG_1LE---_1LA0RA_0LD1LB_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD1LG_1RE---_1RA0LA_0RD1RB_0RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3909_10 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD1RG_1LE---_1LA0RA_0LD1RB_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD1LG_1RE---_1RA0LA_0RD1LB_0RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3909_11 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD1RG_1LE---_1LA0RA_0LD1RD_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD1LG_1RE---_1RA0LA_0RD1LD_0RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3909_12 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD1RG_1LE---_1LA0RA_0LD1RG_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD1LG_1RE---_1RA0LA_0RD1LG_0RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3909_13 : ~halts (TM_from_str "1RB0LF_0RC0RE_1RD1LE_0RE1LB_1LF0LB_0LC1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LE_1LD1RE_0LE1RB_1RF0RB_0RC1LG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3909_14 : ~halts (TM_from_str "1RB0LF_0RC0RE_1RD1LE_0RE1LB_1LF1RD_0LC1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LE_1LD1RE_0LE1RB_1RF1LD_0RC1LG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
