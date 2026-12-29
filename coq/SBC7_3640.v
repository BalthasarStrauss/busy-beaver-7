(* SBC7_3640.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3640) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3640_00 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD0RA_1RC0LE_1LD0LE_0RG1RF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3640_01 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD0RB_1LE1RD_0LG1LA_---1LE_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RF_1RD0LB_1RE1LD_0RG1RA_---1RE_1RB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_3640_02 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD0RE_1RG1RE_1RB1LA_---1LD_0RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3640_03 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD0RF_0RB1LA_0RA---_0LD1LG_1RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RF_1RD0LF_0LB1RA_0LA---_0RD1RG_1LC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_3640_04 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD0RG_0RB0LA_1LA0LF_0LD1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RF_1RD0LG_0LB0RA_1RA0RF_0RD1LC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_3640_05 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD0RG_0RB0LA_1LA1LD_0LD0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RF_1RD0LG_0LB0RA_1RA1RD_0RD0RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_3640_06 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD0RG_0RB0LA_1LA1LD_0RE0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RF_1RD0LG_0LB0RA_1RA1RD_0LE0RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3640_07 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD1LF_---0LA_1RC0LB_---0RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3640_08 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD1LF_---0LA_1RC0LE_---0RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3640_09 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD1LF_---0LA_1RF0LB_1LD0RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3640_10 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD1LF_---0LA_1RF0LE_1LD0RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3640_11 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD1LF_0LA0LA_0RC0LB_---0RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3640_12 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD1LF_0LA0LA_0RC0LE_---0RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3640_13 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD1LF_0LA0LA_0RC1RD_---0RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3640_14 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD1LF_0LA0LA_1RC1RD_---0RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
