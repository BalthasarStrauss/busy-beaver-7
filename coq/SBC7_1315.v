(* SBC7_1315.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1315) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1315_00 : ~halts (TM_from_str "1RB0LB_0RC0LG_0LD0RE_1RE0LA_1LD0RF_1RA0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1315_01 : ~halts (TM_from_str "1RB0LB_0RC0LG_0LD0RE_1RE0LA_1LD0RF_1RA0RB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1315_02 : ~halts (TM_from_str "1RB0LB_0RC0LG_0RD---_1LE0RG_0LF1RA_1RC1LD_0LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RG_0LD---_1RE0LG_0RF1LA_1LC1RD_0RF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1315_03 : ~halts (TM_from_str "1RB0LB_0RC0LG_0RD---_1RE1LF_0RF0LA_1LG1RE_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RG_0LD---_1LE1RF_0LF0RA_1RG1LE_0RD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1315_04 : ~halts (TM_from_str "1RB0LB_0RC0LG_0RD1LA_1LE1RC_0LF0RB_1RC1LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RG_0LD1RA_1RE1LC_0RF0LB_1LC1RD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1315_05 : ~halts (TM_from_str "1RB0LB_0RC0LG_0RD1LA_1LE1RC_0LF0RC_1RC1LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RG_0LD1RA_1RE1LC_0RF0LC_1LC1RD_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1315_06 : ~halts (TM_from_str "1RB0LB_0RC0LG_0RD1LA_1LE1RC_0LF1RB_1RC1LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RG_0LD1RA_1RE1LC_0RF1LB_1LC1RD_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1315_07 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD0LF_0LE1RA_1RB1LC_0RA---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RG_1RD0RF_0RE1LA_1LB1RC_0LA---_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1315_08 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD0LF_0LE1RA_1RB1LC_0RA---_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RG_1RD0RF_0RE1LA_1LB1RC_0LA---_0RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1315_09 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD0LF_0LE1RA_1RB1LC_0RE---_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RG_1RD0RF_0RE1LA_1LB1RC_0LE---_0RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_1315_10 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD0RE_0LA---_1RF---_1RA0RB_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_1315_11 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD0RE_0LA---_1RF---_1RA0RB_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_1315_12 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD0RE_0LA0LC_1RF---_1RA0RB_0RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_1315_13 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD0RE_0LA0LE_1RF0LC_1RC0RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_1315_14 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD0RE_0LA0LE_1RF0LC_1RC0RB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.
