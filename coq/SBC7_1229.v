(* SBC7_1229.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1229) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1229_00 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RE1LD_1LB1RE_0RD1LF_0LC0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LE1RD_1RB1LE_0LD1RF_0RC0LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1229_01 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RE1LD_1LB1RE_0RD1LF_0RD0RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LE1RD_1RB1LE_0LD1RF_0LD0LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1229_02 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RE1LD_1LB1RE_0RD1LF_0RE0LF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LE1RD_1RB1LE_0LD1RF_0LE0RF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1229_03 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RE1LD_1LB1RF_0LD0RC_0RD0LE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LE1RD_1RB1LF_0RD0LC_0LD0RE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1229_04 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RE1LD_1LB1RF_0RD0RC_0RD0LE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LE1RD_1RB1LF_0LD0LC_0LD0RE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1229_05 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RE1LD_1LB1RF_0RD0RD_0RD1LE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LE1RD_1RB1LF_0LD0LD_0LD1RE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1229_06 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RE1LD_1LB1RF_0RD0RF_0RD1LE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LE1RD_1RB1LF_0LD0LF_0LD1RE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_1229_07 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RF0LD_1LE0RC_1LC1LB_0RA0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LF0RD_1RE0LC_1RC1RB_0LA0LB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_1229_08 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RF0LD_1LE0RC_1LC1LB_0RA0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LF0RD_1RE0LC_1RC1RB_0LA0LD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_1229_09 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RF0LD_1RE1LG_1LA---_1RA1RE_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_1229_10 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RF0LD_1RE1LG_1LA---_1RA1RE_0RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_1229_11 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RF0LD_1RE1LG_1LA---_1RA1RE_1LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1229_12 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RF1LD_1LE0RE_0LC1RF_0RD1LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LF1RD_1RE0LE_0RC1LF_0LD1RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1229_13 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RF1LD_1LE0RE_0LC1RF_1LB0LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LF1RD_1RE0LE_0RC1LF_1RB0RA_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1229_14 : ~halts (TM_from_str "1RB0LB_0LC1RG_1RG1LD_0LE---_1LF0RD_1LB0RB_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LG_1LG1RD_0RE---_1RF0LD_1RB0LB_0LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
