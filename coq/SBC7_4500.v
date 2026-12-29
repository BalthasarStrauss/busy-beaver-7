(* SBC7_4500.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4500) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4500_00 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA---_0LF0RE_1LE0RG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LA0RD_1RA---_0RF0LE_1RE0LG_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4500_01 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA---_0LF0RE_1LE0RG_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LA0RD_1RA---_0RF0LE_1RE0LG_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4500_02 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA---_0LF0RF_0LD0RG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LA0RD_1RA---_0RF0LF_0RD0LG_0RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4500_03 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA---_0LF1LA_0LC0RF_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LA0RD_1RA---_0RF1RA_0RC0LF_0LE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4500_04 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA---_0LF1LA_0RA0RE_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LA0RD_1RA---_0RF1RA_0LA0LE_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4500_05 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA---_0LF1LA_0RB0RA_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LA0RD_1RA---_0RF1RA_0LB0LA_0RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4500_06 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA---_0LF1LA_0RB0RG_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LA0RD_1RA---_0RF1RA_0LB0LG_0RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4500_07 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA---_0LF1LA_0RC0RA_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LA0RD_1RA---_0RF1RA_0LC0LA_0RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4500_08 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA---_0LF1LA_0RC0RG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LA0RD_1RA---_0RF1RA_0LC0LG_0RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4500_09 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA---_0LF1LA_0RF0RA_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LA0RD_1RA---_0RF1RA_0LF0LA_0RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4500_10 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA---_0LF1LA_0RG0RG_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LA0RD_1RA---_0RF1RA_0LG0LG_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4500_11 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA---_0LF1LA_1RB0RF_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LA0RD_1RA---_0RF1RA_1LB0LF_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4500_12 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA---_0LF1LF_0RF0RG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LA0RD_1RA---_0RF1RF_0LF0LG_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4500_13 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA---_0LF1LG_0RC0RG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LA0RD_1RA---_0RF1RG_0LC0LG_0RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4500_14 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA---_0LF1LG_0RG0RA_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LA0RD_1RA---_0RF1RG_0LG0LA_0RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
