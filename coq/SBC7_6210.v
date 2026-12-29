(* SBC7_6210.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6210) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6210_00 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD1RE_0LE1RF_1RB0LB_0RC1LG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6210_01 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD1RG_0LE---_1RF0LB_0LA0RB_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6210_02 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD1RG_0LE---_1RF0LB_0LA0RB_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6210_03 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD1RG_0LE---_1RF0LB_0LA0RB_0RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6210_04 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD1RG_0LE0RA_1RF0LB_0RC---_1RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6210_05 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD1RG_0LE0RA_1RF0LB_0RC---_1RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6210_06 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD1RG_0LE0RA_1RF0LB_0RC---_1RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6210_07 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD1RG_0LE0RB_0RF0LB_0LA---_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6210_08 : ~halts (TM_from_str "1RB0RF_0RC1LD_1RD0LC_0LE1RG_0LF1LE_1RF1RB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_6210_09 : ~halts (TM_from_str "1RB0RF_0RC1LD_1RD1LC_0LE0LB_0RF1LB_1RG---_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6210_10 : ~halts (TM_from_str "1RB0RF_0RC1LD_1RD1RA_1RE1LG_0RF---_0LG1RB_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6210_11 : ~halts (TM_from_str "1RB0RF_0RC1LD_1RD1RA_1RE1LG_1LC---_0LG1RB_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=- *)
Lemma sbc7_6210_12 : ~halts (TM_from_str "1RB0RF_0RC1LE_1LD0RA_0RB---_0LF0LA_0LG0LE_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RE_1RD0LA_0LB---_0RF0RA_0RG0RE_1LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_6210_13 : ~halts (TM_from_str "1RB0RF_0RC1LE_1LD0RA_1LB1LF_1LF0LA_0LD0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RE_1RD0LA_1RB1RF_1RF0RA_0RD0RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110101 d1=111101 d1a=111 *)
Lemma sbc7_6210_14 : ~halts (TM_from_str "1RB0RF_0RC1LE_1LD0RA_1LB1LF_1LF0LG_0LD0LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RE_1RD0LA_1RB1RF_1RF0RG_0RD0RA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1] [1;0;1] 15000%N. Qed.
