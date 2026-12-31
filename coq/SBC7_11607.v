(* SBC7_11607.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11607) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11607_00 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD1RB_0LA0RA_0LE1LF_0LB0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD1LB_0RA0LA_0RE1RF_0RB0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11607_01 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD1RB_0LA0RA_0LE1LF_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD1LB_0RA0LA_0RE1RF_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11607_02 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD1RB_0LA0RA_0LE1LF_0LB1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD1LB_0RA0LA_0RE1RF_0RB1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11607_03 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD1RB_0LA0RA_0LE1LF_0LB1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD1LB_0RA0LA_0RE1RF_0RB1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11607_04 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD1RB_0LA0RA_0LF---_---1LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD1LB_0RA0LA_0RF---_---1RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11607_05 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD1RB_0LA0RA_0LF---_---1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD1LB_0RA0LA_0RF---_---1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11607_06 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD1RB_0LA0RA_0LF---_0RD1LG_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD1LB_0RA0LA_0RF---_0LD1RG_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11607_07 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD1RB_0LA0RA_0LF---_0RF1LG_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD1LB_0RA0LA_0RF---_0LF1RG_0RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11607_08 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD1RB_0LA0RA_0LF---_1LA1LG_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD1LB_0RA0LA_0RF---_1RA1RG_0RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11607_09 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD1RB_0LA0RA_0LF---_1LC1LG_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD1LB_0RA0LA_0RF---_1RC1RG_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11607_10 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD1RB_0LA0RA_0LF---_1LG0RE_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD1LB_0RA0LA_0RF---_1RG0LE_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11607_11 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD1RB_0LA0RA_0LF---_1RA1LG_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD1LB_0RA0LA_0RF---_1LA1RG_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11607_12 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD1RB_0LA0RA_0LF---_1RB1LG_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD1LB_0RA0LA_0RF---_1LB1RG_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11607_13 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD1RB_0LA0RE_0LF---_0RA1LG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD1LB_0RA0LE_0RF---_0LA1RG_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11607_14 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD1RB_0LA0RF_0LF---_0RD1LG_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD1LB_0RA0LF_0RF---_0LD1RG_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
