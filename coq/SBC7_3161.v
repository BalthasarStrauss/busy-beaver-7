(* SBC7_3161.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3161) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3161_00 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RE0RD_0RB0LB_1LA1LC_1RD1RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_3161_01 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RE0RD_0RB0LB_1LA1LG_1RD1LC_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_3161_02 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RE0RD_0RB0LB_1LA1LG_1RD1LG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3161_03 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RE0RD_0RB0LB_1LA1LG_1RD1RC_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_3161_04 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RE0RD_0RB1RD_1LA0LG_1LD0LG_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3161_05 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RE0RD_0RB1RD_1LA0LG_1LD1RC_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3161_06 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RE0RD_0RB1RD_1LA0LG_1RD1RC_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3161_07 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RF1LD_1LE0RB_0LC0LG_0RD0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LF_1LF1RD_1RE0LB_0RC0RG_0LD0RA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3161_08 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RF1LD_1LE0RB_0LC0RG_0RD0LA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LF_1LF1RD_1RE0LB_0RC0LG_0LD0RA_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3161_09 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RF1LD_1LE0RB_0LC1LG_0RD0LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LF_1LF1RD_1RE0LB_0RC1RG_0LD0RA_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3161_10 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RF1LD_1LE0RB_0LC1RG_0RD---_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LF_1LF1RD_1RE0LB_0RC1LG_0LD---_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3161_11 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RF1LD_1LE0RB_0LC1RG_0RD0LA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LF_1LF1RD_1RE0LB_0RC1LG_0LD0RA_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3161_12 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RF1LD_1LE0RB_0LC1RG_1LB0RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LF_1LF1RD_1RE0LB_0RC1LG_1RB0LD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=110110 d1a=- *)
Lemma sbc7_3161_13 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RF1LD_1LE0RB_1LB---_0RG0LA_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LF_1LF1RD_1RE0LB_1RB---_0LG0RA_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_3161_14 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RF1RD_1LE1RE_0RF0LD_0RG0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.
