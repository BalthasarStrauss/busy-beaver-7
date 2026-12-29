(* SBC7_3642.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3642) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3642_00 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD1LF_1RD0LA_1RC0RC_---0RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3642_01 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD1LF_1RE0LA_0RC1LD_---0RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3642_02 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD1LF_1RE0LA_1RC1LD_---0RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3642_03 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD1LG_1RE1LD_1LB0RD_1LG0LB_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RF_1RD1RG_1LE1RD_1RB0LD_1RG0RB_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3642_04 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD1RA_0LE0LA_1RF1LD_0RC0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3642_05 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD1RD_1RF0LA_1LA1RC_1RG0RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3642_06 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD1RE_1LE1RD_0LG1LA_---1LE_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RF_1RD1LE_1RE1LD_0RG1RA_---1RE_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_3642_07 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD0LB_1LA1RG_0RB1LA_0LE1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3642_08 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD0RB_1LE1RD_0LG1LA_---1LE_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RF_1LD0LB_1RE1LD_0RG1RA_---1RE_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3642_09 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD1RA_1LD1LA_0RF0RB_1LE1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RF_1LD1LA_1RD1RA_0LF0LB_1RE1RG_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3642_10 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD1RE_1LE0RE_0RA0LF_---1LG_0LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3642_11 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD1RE_1LE0RE_0RA0LF_---1LG_0LD1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3642_12 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD1RE_1LE0RE_0RA0LF_---1LG_0LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3642_13 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD1RE_1LE0RE_0RA0LF_---1LG_0LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3642_14 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD1RE_1LE1RD_0LG1LA_---1LE_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RF_1LD1LE_1RE1LD_0RG1RA_---1RE_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
