(* SBC7_4558.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4558) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4558_00 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD---_1LE0RF_0LB1RA_0LG1RC_0RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD---_1RE0LF_0RB1LA_0RG1LC_0LE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4558_01 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD---_1LE0RF_0LB1RA_0LG1RC_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD---_1RE0LF_0RB1LA_0RG1LC_1LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4558_02 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD---_1LE1RF_0LB0RA_0RD0LG_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD---_1RE1LF_0RB0LA_0LD0RG_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4558_03 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD---_1LE1RF_0LB0RA_0RD1LG_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD---_1RE1LF_0RB0LA_0LD1RG_0RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4558_04 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD---_1LE1RF_0LB1RA_0RD1LA_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD---_1RE1LF_0RB1LA_0LD1RA_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4558_05 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD---_1LE1RF_0LB1RA_0RD1LA_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD---_1RE1LF_0RB1LA_0LD1RA_0LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4558_06 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD---_1RE1RF_0LB1LF_1RA0LB_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4558_07 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD---_1RE1RF_1LD1LF_1RA0LB_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4558_08 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD0LA_1LE0LF_0LB0LA_0RB---_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD0RA_1RE0RF_0RB0RA_0LB---_0LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4558_09 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD0LA_1LE0RE_0LB1LF_0RF1RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD0RA_1RE0LE_0RB1RF_0LF1LC_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4558_10 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD0LA_1LE0RE_0LB1LF_0RG---_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD0RA_1RE0LE_0RB1RF_0LG---_0RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4558_11 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD0LA_1LE0RE_0LB1RF_0RD1LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD0RA_1RE0LE_0RB1LF_0LD1RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4558_12 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD0LA_1LE0RE_0LF1RC_0RG1LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD0RA_1RE0LE_0RF1LC_0LG1RD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4558_13 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD0LA_1LE0RE_0LF1RC_1RC1LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD0RA_1RE0LE_0RF1LC_1LC1RD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4558_14 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD0LA_1LE0RE_0LF1RC_1RC1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD0RA_1RE0LE_0RF1LC_1LC1LG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
