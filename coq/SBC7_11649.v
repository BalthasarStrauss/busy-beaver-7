(* SBC7_11649.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11649) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11649_00 : ~halts (TM_from_str "1RB1RE_0RC0RA_0LD0RG_0LA0LE_1LF1RE_1RC0LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11649_01 : ~halts (TM_from_str "1RB1RE_0RC0RA_0LD0RG_0LE0LE_1LF1RE_1RC0LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11649_02 : ~halts (TM_from_str "1RB1RE_0RC0RA_0LD0RG_0LE0RC_1LF1RE_1RC0LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11649_03 : ~halts (TM_from_str "1RB1RE_0RC0RA_0LD0RG_1LD0LE_1LF1LG_1RC0LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11649_04 : ~halts (TM_from_str "1RB1RE_0RC0RA_0LD0RG_1RC0LE_1LF1RE_1RC0LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11649_05 : ~halts (TM_from_str "1RB1RE_0RC0RA_0LD0RG_1RC0LE_1LF1RE_1RC0LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_11649_06 : ~halts (TM_from_str "1RB1RE_0RC0RA_0LD1LG_0LE---_1LA1LF_1LG0LF_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LA_0RD1RG_0RE---_1RA1RF_1RG0RF_0RB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_11649_07 : ~halts (TM_from_str "1RB1RE_0RC0RA_0LD1RF_0LA0LE_1LD0LG_1RA---_1LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11649_08 : ~halts (TM_from_str "1RB1RE_0RC0RA_0LD1RG_0LA0LE_1LF0RB_1RC0LF_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110101 d1=100101 d1a=101 *)
Lemma sbc7_11649_09 : ~halts (TM_from_str "1RB1RE_0RC0RA_0LD1RG_0LA0RG_1LF0LD_1LG0LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11649_10 : ~halts (TM_from_str "1RB1RE_0RC0RA_0RD0LE_0LE---_1LF0LB_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11649_11 : ~halts (TM_from_str "1RB1RE_0RC0RA_0RD0LE_1LB---_1LF0LB_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_11649_12 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD---_0RA0RD_0LF0RG_1LG0LF_1RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=101001 d1a=- *)
Lemma sbc7_11649_13 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD0LB_1LE0RB_1RF0LC_1RB0RG_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=101001 d1a=- *)
Lemma sbc7_11649_14 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD0LB_1LE0RB_1RF0LC_1RB0RG_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.
