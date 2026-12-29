(* SBC7_6177.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6177) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_6177_00 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD1LG_1LE0RA_0LF0LD_1RB0LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RE_1RD1RG_1RE0LA_0RF0RD_1LB0RC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_6177_01 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD1LG_1LE0RA_0LF0LD_1RG0LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RE_1RD1RG_1RE0LA_0RF0RD_1LG0RC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_6177_02 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD1RF_0LE0RA_1RF0LC_0RG---_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_6177_03 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD1RF_0LE0RA_1RF0LF_0RG---_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_6177_04 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD1RF_0LE0RA_1RG0LF_0RG---_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_6177_05 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD1RF_0LE1LF_1RF0LC_0RG---_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_6177_06 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD1RF_0LE1LF_1RG0LF_0RG---_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6177_07 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD---_0LE0LE_1RF1LD_1LG1RA_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6177_08 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD---_0LE0RE_1RF1LD_1LG1RA_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6177_09 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD0LG_1LB0RG_0LA1LF_1LD---_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RE_1LD0RG_1RB0LG_0RA1RF_1RD---_0RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6177_10 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD1LD_0LE---_1RF1LB_1LG1RA_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_6177_11 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD1LG_1LE0RA_1LC1LF_0LD0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RE_1LD1RG_1RE0LA_1RC1RF_0RD0RA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_6177_12 : ~halts (TM_from_str "1RB0RF_0RC0LF_0RD0LA_1LE1RB_0LF---_1LG1LE_0RD1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_6177_13 : ~halts (TM_from_str "1RB0RF_0RC0LF_0RD0LA_1LE1RB_0LF---_1LG1LE_0RG1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6177_14 : ~halts (TM_from_str "1RB0RF_0RC0LF_0RD1RC_1LD1LE_1LA0LG_---1LB_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RF_0LD1LC_1RD1RE_1RA0RG_---1RB_1RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
