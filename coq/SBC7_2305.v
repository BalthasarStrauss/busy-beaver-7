(* SBC7_2305.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2305) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2305_00 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD1LB_1LE1LG_0RB1LF_---1RD_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD1RB_1RE1RG_0LB1RF_---1LD_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2305_01 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD1LB_1LE1LG_1RC1LF_---0RB_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD1RB_1RE1RG_1LC1RF_---0LB_0RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2305_02 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD1LB_1RE1LF_0RB0LF_0LA0RG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD1RB_1LE1RF_0LB0RF_0RA0LG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2305_03 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD1LB_1RE1LF_0RB0LF_0LA0RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD1RB_1LE1RF_0LB0RF_0RA0LG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2305_04 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD1LB_1RE1LF_0RB1LF_0LA0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD1RB_1LE1RF_0LB1RF_0RA0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2305_05 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD1LB_1RE1LG_0RB0LF_---0RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD1RB_1LE1RG_0LB0RF_---0LD_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2305_06 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD1LB_1RE1LG_0RB0LF_1LE0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD1RB_1LE1RG_0LB0RF_1RE0LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2305_07 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD1LB_1RE1LG_0RB0LF_1RE0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD1RB_1LE1RG_0LB0RF_1LE0LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2305_08 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD1LB_1RE1LG_0RB1LF_---0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD1RB_1LE1RG_0LB1RF_---0LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2305_09 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD1LB_1RE1LG_0RB1LF_---0RG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD1RB_1LE1RG_0LB1RF_---0LG_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2305_10 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD1LB_1RE1LG_0RB1LF_0LA0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD1RB_1LE1RG_0LB1RF_0RA0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2305_11 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD1LB_1RE1LG_0RB1LF_0LA0RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD1RB_1LE1RG_0LB1RF_0RA0LB_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2305_12 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD1LB_1RE1LG_0RB1LF_0LD0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD1RB_1LE1RG_0LB1RF_0RD0LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2305_13 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD1LB_1RE1LG_0RB1LF_0RB0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD1RB_1LE1RG_0LB1RF_0LB0LE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2305_14 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD1LB_1RE1LG_0RB1LF_0RE0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD1RB_1LE1RG_0LB1RF_0LE0RF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
