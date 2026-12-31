(* SBC7_11683.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11683) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11683_00 : ~halts (TM_from_str "1RB1RE_0RC1LF_0LD1RG_1LA1LB_---1RC_0LG0LA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_0RD1LG_1RA1RB_---1LC_0RG0RA_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11683_01 : ~halts (TM_from_str "1RB1RE_0RC1LF_0LD1RG_1LA1LF_---1LB_0LG0LA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_0RD1LG_1RA1RF_---1RB_0RG0RA_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11683_02 : ~halts (TM_from_str "1RB1RE_0RC1LF_0LD1RG_1LA1LF_---1LD_0LG0LA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_0RD1LG_1RA1RF_---1RD_0RG0RA_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11683_03 : ~halts (TM_from_str "1RB1RE_0RC1LF_0LD1RG_1LA1LF_---1LD_0LG0LA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_0RD1LG_1RA1RF_---1RD_0RG0RA_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11683_04 : ~halts (TM_from_str "1RB1RE_0RC1LF_0LD1RG_1RC1LA_---1LB_0LG0LA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_0RD1LG_1LC1RA_---1RB_0RG0RA_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11683_05 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD0LE_1LA1LF_0RA0LD_0LE0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD0RE_1RA1RF_0LA0RD_0RE0RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11683_06 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD0RD_0LA0RA_0LB---_0LG1RF_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD0LD_0RA0LA_0RB---_0RG1LF_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11683_07 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD0RD_0LA0RB_0LB---_0LG---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD0LD_0RA0LB_0RB---_0RG---_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11683_08 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD0RD_0LA0RB_0LB---_1RA0LG_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD0LD_0RA0LB_0RB---_1LA0RG_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11683_09 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD0RD_0LA0RB_0LB0LB_0LG---_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD0LD_0RA0LB_0RB0RB_0RG---_1RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11683_10 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD0RD_0LA0RB_0LB1LD_0LG---_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD0LD_0RA0LB_0RB1RD_0RG---_1RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11683_11 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD0RD_0LA0RB_0LE1LA_---0LG_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD0LD_0RA0LB_0RE1RA_---0RG_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11683_12 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD0RD_0LA0RB_1LA0LB_0LG---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD0LD_0RA0LB_1RA0RB_0RG---_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11683_13 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD0RD_0LA1LA_0LB---_0LG0RC_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD0LD_0RA1RA_0RB---_0RG0LC_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11683_14 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD1LG_0LA---_0LB1RB_0LG0RE_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD1RG_0RA---_0RB1LB_0RG0LE_0LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
