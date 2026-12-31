(* SBC7_12117.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12117) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12117_00 : ~halts (TM_from_str "1RB1RF_1RC0LA_1LD0RG_1RB0LE_1LD1LC_1RD---_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12117_01 : ~halts (TM_from_str "1RB1RF_1RC0LA_1LD0RG_1RB0LE_1LD1LC_1RD---_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=11 *)
Lemma sbc7_12117_02 : ~halts (TM_from_str "1RB1RF_1RC0LA_1RD0RG_1RE0RC_0LF1RB_0LC0LB_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12117_03 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD---_0LE1LD_1RE1RF_0RB0RG_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12117_04 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD---_0LE1LD_1RE1RF_0RB0RG_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12117_05 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD---_0LE1LD_1RE1RF_0RB0RG_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_12117_06 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1LE_0LF0LC_1LB0RA_0RA1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1RE_0RF0RC_1RB0LA_0LA1RG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12117_07 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1RC_---1LE_0LG1LF_1LB0RA_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1LC_---1RE_0RG1RF_1RB0LA_1LG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12117_08 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1RC_---1LE_0LG1LF_1LB0RA_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1LC_---1RE_0RG1RF_1RB0LA_1LG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12117_09 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1RC_0RB1LE_0LG1LF_1LB0RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1LC_0LB1RE_0RG1RF_1RB0LA_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12117_10 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1RC_1LG1LE_1LD1LF_1LB0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1LC_1RG1RE_1RD1RF_1RB0LA_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12117_11 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1RC_1RA1LE_1LG1LF_1LB0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1LC_1LA1RE_1RG1RF_1RB0LA_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12117_12 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1RF_---1LE_0LA1LE_0RB0RG_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12117_13 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1RF_---1LE_0LA1LE_0RB0RG_1RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_12117_14 : ~halts (TM_from_str "1RB1RF_1RC0LB_0RD---_1LE0RE_0RA1LE_1RD0LG_0LE1LG") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.
