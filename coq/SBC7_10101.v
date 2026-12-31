(* SBC7_10101.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10101) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10101_00 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD1LD_1LC0RE_1LF1RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD1RD_1RC0LE_1RF1LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_10101_01 : ~halts (TM_from_str "1RB1LF_1RC1LA_1LD0RE_1LB1LC_1RD0RF_0LD0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_1RD0LE_1RB1RC_1LD0LF_0RD0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10101_02 : ~halts (TM_from_str "1RB1LF_1RC1LA_1LD1RC_1LB1RE_---0RC_0LB0LG_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RA_1RD1LC_1RB1LE_---0LC_0RB0RG_1RE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_10101_03 : ~halts (TM_from_str "1RB1LF_1RC1LB_0RD0RB_1LE0RA_0LF---_0RG0LA_1LB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_10101_04 : ~halts (TM_from_str "1RB1LF_1RC1LB_0RD0RB_1LE0RA_0LF---_0RG0LA_1RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_10101_05 : ~halts (TM_from_str "1RB1LF_1RC1LB_0RD0RB_1LE0RG_0LF---_0RG0LA_1RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10101_06 : ~halts (TM_from_str "1RB1LF_1RC1LB_0RD1RF_0LE---_1LA0RD_0RG0RC_1RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_10101_07 : ~halts (TM_from_str "1RB1LF_1RC1LB_0RD1RF_0LE---_1LA0RF_0RG0RC_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10101_08 : ~halts (TM_from_str "1RB1LF_1RC1LB_0RD1RF_0LE---_1LA1LA_0RG0RC_1RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10101_09 : ~halts (TM_from_str "1RB1LF_1RC1LB_0RD1RF_0LE---_1RD1LA_0RG0RC_1RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_10101_10 : ~halts (TM_from_str "1RB1LF_1RC1LB_0RD1RG_0LE0LD_0LA---_1RC0LA_1LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10101_11 : ~halts (TM_from_str "1RB1LF_1RC1LB_0RD1RG_0LE0LD_1LA---_0LA0LG_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10101_12 : ~halts (TM_from_str "1RB1LF_1RC1LB_0RD1RG_1RE0LE_1LA---_0RD0RB_0LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10101_13 : ~halts (TM_from_str "1RB1LF_1RC1LB_0RD1RG_1RE0LF_0LD---_1LA0RD_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10101_14 : ~halts (TM_from_str "1RB1LF_1RC1LB_1LC1RD_0LE0RC_1LA0RF_0RG---_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
