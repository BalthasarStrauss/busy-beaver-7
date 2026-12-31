(* SBC7_11306.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11306) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=- *)
Lemma sbc7_11306_00 : ~halts (TM_from_str "1RB1RD_0RC1LE_1LD0RA_0RB---_0LF0LA_0LG0LE_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1RE_1RD0LA_0LB---_0RF0RA_0RG0RE_1LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11306_01 : ~halts (TM_from_str "1RB1RD_0RC1LE_1LD1RA_0LE0RG_1RB0RF_0LC0RB_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11306_02 : ~halts (TM_from_str "1RB1RD_0RC1LE_1LD1RA_0LE1RG_1RB0RF_0LC0RB_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11306_03 : ~halts (TM_from_str "1RB1RD_0RC1LE_1LD1RA_0LE1RG_1RB0RF_0LC0RB_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11306_04 : ~halts (TM_from_str "1RB1RD_0RC1LE_1LD1RC_1RE0RB_0RA0LF_---1LG_1RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_11306_05 : ~halts (TM_from_str "1RB1RD_0RC1LE_1RD---_1RE0LB_1LF0RG_1LD0LB_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_11306_06 : ~halts (TM_from_str "1RB1RD_0RC1LE_1RD---_1RE0LB_1LF0RG_1LD0LB_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_11306_07 : ~halts (TM_from_str "1RB1RD_0RC1LE_1RD---_1RE0LB_1LF0RG_1LD0LB_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_11306_08 : ~halts (TM_from_str "1RB1RD_0RC1LE_1RD---_1RE0LB_1LF0RG_1LD0LB_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11306_09 : ~halts (TM_from_str "1RB1RD_0RC1LF_0LD1RA_0RE---_1LF0RB_0LG0LA_1RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11306_10 : ~halts (TM_from_str "1RB1RD_0RC1LF_0LD1RA_0RE---_1LF0RB_0LG0RE_1RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11306_11 : ~halts (TM_from_str "1RB1RD_0RC1LF_0LD1RA_0RE0RB_1LF---_0LG0RD_1RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11306_12 : ~halts (TM_from_str "1RB1RD_0RC1LF_0LD1RA_1RE---_1LE0RB_0LG0RE_1RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11306_13 : ~halts (TM_from_str "1RB1RD_0RC1LF_0LD1RA_1RE0RB_1LD---_0LG0RD_1RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11306_14 : ~halts (TM_from_str "1RB1RD_0RC1LF_0LD1RG_1LE---_0LA0RB_0LG1RA_0RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
