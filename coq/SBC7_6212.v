(* SBC7_6212.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6212) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6212_00 : ~halts (TM_from_str "1RB0RF_0RC1LF_1RD---_1RE0LB_1RF1LE_1LG1RA_0RD1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6212_01 : ~halts (TM_from_str "1RB0RF_0RC1LF_1RD0LC_0LE---_0LF1LE_1RF1RG_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6212_02 : ~halts (TM_from_str "1RB0RF_0RC1LF_1RD0LE_0LC---_0LF1LE_1RF1RG_1RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6212_03 : ~halts (TM_from_str "1RB0RF_0RC1LF_1RD1LG_1RE---_1RF1LE_1RG1RA_1LG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6212_04 : ~halts (TM_from_str "1RB0RF_0RC1LF_1RD1RA_1RE1LE_0LA1RG_1LC0RB_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6212_05 : ~halts (TM_from_str "1RB0RF_0RC1LG_0LC1RD_0RE0RB_1LF1RA_0LG---_1RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6212_06 : ~halts (TM_from_str "1RB0RF_0RC1LG_0LD---_1LE1RG_1RF1LE_0RD1LG_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_6212_07 : ~halts (TM_from_str "1RB0RF_0RC1LG_0LD0LB_1LE---_1RF0LC_1RA0RE_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6212_08 : ~halts (TM_from_str "1RB0RF_0RC1LG_1LD---_0LE0LF_1RF1LD_1RG0LA_0LE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_6212_09 : ~halts (TM_from_str "1RB0RF_0RC1LG_1LD0RA_1LE1LF_0RD0LB_1RB0LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RG_1RD0LA_1RE1RF_0LD0RB_1LB0RC_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6212_10 : ~halts (TM_from_str "1RB0RF_0RC1LG_1LD1RA_0LE0RB_0RF0LB_0LA---_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6212_11 : ~halts (TM_from_str "1RB0RF_0RC1LG_1LD1RA_0LE0RB_0RF0LB_0LA---_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6212_12 : ~halts (TM_from_str "1RB0RF_0RC1LG_1LD1RA_0LE0RB_1RF0LB_0LA---_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6212_13 : ~halts (TM_from_str "1RB0RF_0RC1LG_1LD1RA_0LE0RB_1RF0LB_0LA---_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6212_14 : ~halts (TM_from_str "1RB0RF_0RC1LG_1RD0RB_1RE1RA_0LF0LB_1RB1LA_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.
