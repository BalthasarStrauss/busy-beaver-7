(* SBC7_3732.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3732) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3732_00 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0LF_1RD0LA_1RC0RC_---0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3732_01 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0LF_1RE0LA_0RC1LD_---0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3732_02 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0LF_1RE0LA_1RC1LD_---0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3732_03 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0RA_0RE0LA_1LD1RC_---0LG_1RG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3732_04 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0RA_0RE0LA_1LD1RE_---0LG_1RG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3732_05 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0RA_1RC0LE_1LD0LC_0RC1RG_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3732_06 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0RA_1RC0LE_1LD0LE_0RC1RG_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3732_07 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0RA_1RF0LA_1LD1RC_---0LG_1RG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3732_08 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0RA_1RF0LA_1LD1RE_---0LG_1RG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3732_09 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0RD_0LB1RE_0RC0LD_0LE1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RF_1RD0LD_0RB1LE_0LC0RD_0RE1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_3732_10 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD1RD_1RG0LE_0RA1LA_---0LA_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_3732_11 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD1RD_1RG1RE_0RA1LA_---0LA_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_3732_12 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD1RD_1RG1RE_0RA1LA_---0LA_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_3732_13 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD1RG_0LA1RE_1LD0RF_1LD0RB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_3732_14 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD1RG_1RF1LA_0RF---_0LC0RB_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.
