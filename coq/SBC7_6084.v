(* SBC7_6084.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6084) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6084_00 : ~halts (TM_from_str "1RB0RE_1RC1LG_1LD0RA_1LE0LD_0LA0LF_---0LG_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RG_1RD0LA_1RE0RD_0RA0RF_---0RG_1LC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6084_01 : ~halts (TM_from_str "1RB0RE_1RC1LG_1LD0RA_1LE0LD_0LA0LF_---1LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RG_1RD0LA_1RE0RD_0RA0RF_---1RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_6084_02 : ~halts (TM_from_str "1RB0RE_1RC1RA_0LD1RE_0LA0RE_1LF0LC_0LG0RB_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_6084_03 : ~halts (TM_from_str "1RB0RE_1RC1RA_0LD1RE_0LA1RD_1LF0LC_0LG0RB_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1111 d1=0111 d1a=- *)
Lemma sbc7_6084_04 : ~halts (TM_from_str "1RB0RE_1RC1RA_0RD0RD_1LE0RA_1LA0LF_0LG1LG_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1111 d1=0111 d1a=- *)
Lemma sbc7_6084_05 : ~halts (TM_from_str "1RB0RE_1RC1RA_0RD1LA_1LE0RA_1LA0LF_0LG1LG_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_6084_06 : ~halts (TM_from_str "1RB0RE_1RC1RA_1LC0RD_1RA1LD_1LF0LE_1LB0LG_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_6084_07 : ~halts (TM_from_str "1RB0RE_1RC1RA_1RD1LE_1LC0RA_1LG0RF_---0LD_0RG1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;1;1;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_6084_08 : ~halts (TM_from_str "1RB0RE_1RC1RA_1RD1LE_1LC0RA_1LG0RF_---0LD_1LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;1;1;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_6084_09 : ~halts (TM_from_str "1RB0RE_1RC1RA_1RD1LE_1LC0RA_1LG0RF_---0LD_1LC1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;1;1;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_6084_10 : ~halts (TM_from_str "1RB0RE_1RC1RA_1RD1LE_1LC0RA_1LG0RF_---0LG_1LC1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;1;1;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6084_11 : ~halts (TM_from_str "1RB0RE_1RC1RB_0RD0RG_1RE1LD_1LA0LF_1LC1LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_6084_12 : ~halts (TM_from_str "1RB0RE_1RC1RB_0RD0RG_1RE1LD_1LA0LF_1LD1LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6084_13 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LD---_1RF0LE_0RF0RC_0LC0RG_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6084_14 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LD---_1RF0LE_0RF0RC_0LC0RG_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
