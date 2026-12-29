(* SBC7_7414.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7414) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_7414_00 : ~halts (TM_from_str "1RB1LC_0LA1RF_1LD0RB_1LE1LG_1RB0LG_0RE1LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LF_1RD0LB_1RE1RG_1LB0RG_0LE1RC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7414_01 : ~halts (TM_from_str "1RB1LC_0LA1RF_1RD0LB_1RF0RE_0RD---_1RG0RG_1LC0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7414_02 : ~halts (TM_from_str "1RB1LC_0LA1RF_1RD0LB_1RF0RE_0RD0RG_1LC0RA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7414_03 : ~halts (TM_from_str "1RB1LC_0LA1RF_1RD0LB_1RF0RE_0RD0RG_1LC0RA_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_7414_04 : ~halts (TM_from_str "1RB1LC_0LA1RF_1RD0RB_1LA1LE_0LD1RA_0RE0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_7414_05 : ~halts (TM_from_str "1RB1LC_0LA1RF_1RD1LB_0RE0RD_1RA1LA_---1RG_0RD0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7414_06 : ~halts (TM_from_str "1RB1LC_0LA1RF_1RD1LB_0RE0RD_1RA1RC_---0RG_1LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7414_07 : ~halts (TM_from_str "1RB1LC_0LA1RF_1RD1LB_0RE0RD_1RA1RF_---0RG_1LC0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7414_08 : ~halts (TM_from_str "1RB1LC_0LA1RF_1RD1LB_0RE0RD_1RA1RF_---0RG_1LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;1;0;1;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7414_09 : ~halts (TM_from_str "1RB1LC_0LA1RF_1RD1LB_0RE0RD_1RA1RF_---1RG_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7414_10 : ~halts (TM_from_str "1RB1LC_0LA1RF_1RD1LC_---0LE_0RF1LA_1RG0RD_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7414_11 : ~halts (TM_from_str "1RB1LC_0LA1RF_1RD1LE_0RB1LE_0LF0LC_0RG0LD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LF_1LD1RE_0LB1RE_0RF0RC_0LG0RD_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7414_12 : ~halts (TM_from_str "1RB1LC_0LA1RF_1RD1RG_0RB1LE_0LF0LC_0RC0LD_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LF_1LD1LG_0LB1RE_0RF0RC_0LC0RD_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7414_13 : ~halts (TM_from_str "1RB1LC_0LA1RG_0LD1LE_1RE1LF_0RF---_1LB0RC_0RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LG_0RD1RE_1LE1RF_0LF---_1RB0LC_0LG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7414_14 : ~halts (TM_from_str "1RB1LC_0LA1RG_0LD1LE_1RE1LF_0RF0LB_1LB0RC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LG_0RD1RE_1LE1RF_0LF0RB_1RB0LC_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
