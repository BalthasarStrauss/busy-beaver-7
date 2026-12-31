(* SBC7_11685.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11685) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11685_00 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD1RB_0LA---_0LB1LB_0LG0RE_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD1LB_0RA---_0RB1RB_0RG0LE_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11685_01 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD1RB_0LA---_0LB1LG_0LG0RE_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD1LB_0RA---_0RB1RG_0RG0LE_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11685_02 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD1RB_0LA---_0LB1RB_0LG0RE_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD1LB_0RA---_0RB1LB_0RG0LE_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11685_03 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD1RB_0LA---_0LB1RG_0LG0RE_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD1LB_0RA---_0RB1LG_0RG0LE_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11685_04 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD1RB_0LA---_1LA0LB_0LG0RC_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD1LB_0RA---_1RA0RB_0RG0LC_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11685_05 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD1RB_0LA0RG_0LE1LC_0LD0RC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD1LB_0RA0LG_0RE1RC_0RD0LC_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11685_06 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD1RB_0LA1RF_0LE1LC_---0LG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD1LB_0RA1LF_0RE1RC_---0RG_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11685_07 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD1RB_0LA1RG_0LB0LD_1LD0RC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD1LB_0RA1LG_0RB0RD_1RD0LC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11685_08 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD1RB_1LA1LF_0RA0LD_0LE0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD1LB_1RA1RF_0LA0RD_0RE0RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11685_09 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD1RB_1LA1RE_---0LB_0LG0LA_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD1LB_1RA1LE_---0RB_0RG0RA_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11685_10 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD1RB_1LA1RE_---0LB_0LG0LA_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD1LB_1RA1LE_---0RB_0RG0RA_1RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11685_11 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD1RB_1LA1RE_---0LB_0LG0LA_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD1LB_1RA1LE_---0RB_0RG0RA_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11685_12 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD1RG_0LA0RA_0LB---_0LG1LD_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD1LG_0RA0LA_0RB---_0RG1RD_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=00 qR=00 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11685_13 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD1RG_0LA0RB_0LF---_0RG0LB_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C D [0;0] [0;0] [1;0] [0;0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11685_14 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD1RG_0LA0RB_1LD---_0RF0LE_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
