(* SBC7_3751.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3751) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3751_00 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD1LC_1RE1LA_1RB0LD_1RA0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_3751_01 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD1RG_0LA1RE_1LD0RF_1LD0RB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_3751_02 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD1RG_1LF1LE_1LA0LD_0LE0RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_0RD1LG_1RF1RE_1RA0RD_0RE0LC_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3751_03 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD---_1LE1RB_0LF0RA_0LA0LG_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD---_1RE1LB_0RF0LA_0RA0RG_0RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3751_04 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD---_1LE1RB_0LF0RA_0LA0LG_1RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD---_1RE1LB_0RF0LA_0RA0RG_1LD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3751_05 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD0RG_1LE1RD_0LF1LA_1RD1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD0LG_1RE1LD_0RF1RA_1LD1RC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3751_06 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LC1RD_---1LE_1LG1LF_1LA0LG_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1RC1LD_---1RE_1RG1RF_1RA0RG_0LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_3751_07 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0LA_1LG1LC_---0RF_1RG0LC_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD0RA_1RG1RC_---0LF_1LG0RC_1RF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;1;1;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3751_08 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RA_0RF0LA_1LA1RD_1RC0LG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3751_09 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RA_0RF0LA_1LA1RD_1RC1LG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3751_10 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RA_0RF0LA_1LA1RD_1RC1LG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3751_11 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RA_0RG0LA_1LA1RD_1RC---_1RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3751_12 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RA_0RG0LA_1LA1RD_1RC---_1RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3751_13 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RA_0RG0LA_1LA1RD_1RC---_1RC0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=1 *)
Lemma sbc7_3751_14 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RA_1LA0LE_0LB0LC_0RG0LB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;1;0] [1] [1;0;1] 15000%N. Qed.
