(* SBC7_12423.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12423) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_12423_00 : ~halts (TM_from_str "1RB1RG_1LC1RC_0RD0LB_0RA0LE_1LF0RD_1RF0LB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_12423_01 : ~halts (TM_from_str "1RB1RG_1LC1RC_0RD0LD_0LE1LD_1RF1LB_0RA0RF_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12423_02 : ~halts (TM_from_str "1RB1RG_1LC1RC_0RE0LD_1LA1LF_1RB1RA_1RE0LD_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12423_03 : ~halts (TM_from_str "1RB1RG_1LC1RC_0RE0LD_1LE1LF_0RD1RA_1RE0LD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12423_04 : ~halts (TM_from_str "1RB1RG_1LC1RC_0RE0LD_1LE1LF_0RD1RA_1RE0LD_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_12423_05 : ~halts (TM_from_str "1RB1RG_1LC1RC_0RE0LD_1LE1LF_1RB1RA_1RE0LD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_12423_06 : ~halts (TM_from_str "1RB1RG_1LC1RC_0RE0LD_1LE1LF_1RB1RA_1RE0LD_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12423_07 : ~halts (TM_from_str "1RB1RG_1LC1RC_0RF0LD_1LE1LC_1RE1RA_1RB0RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12423_08 : ~halts (TM_from_str "1RB1RG_1LC1RC_0RF0LD_1LE1LC_1RE1RA_1RB0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=010111 d1a=- *)
Lemma sbc7_12423_09 : ~halts (TM_from_str "1RB1RG_1LC1RC_1LE1LD_0LE0RF_1RF0LB_0RA1RD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_12423_10 : ~halts (TM_from_str "1RB1RG_1LC1RC_1LF0RD_---1LE_0LB0RF_1RG0LE_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LC_1RF0LD_---1RE_0RB0LF_1LG0RE_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_12423_11 : ~halts (TM_from_str "1RB1RG_1LC1RC_1LF0RD_---1LE_0LB0RF_1RG0LE_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LC_1RF0LD_---1RE_0RB0LF_1LG0RE_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_12423_12 : ~halts (TM_from_str "1RB1RG_1LC1RC_1LF0RD_---1LE_0LB1RG_1RG0LE_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LC_1RF0LD_---1RE_0RB1LG_1LG0RE_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_12423_13 : ~halts (TM_from_str "1RB1RG_1LC1RC_1LF0RD_1LE0LD_0LC0RA_1RE0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LC_1RF0LD_1RE0RD_0RC0LA_1LE0LD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010001 d1=010111 d1a=- *)
Lemma sbc7_12423_14 : ~halts (TM_from_str "1RB1RG_1LC1RC_1RF1LD_1LE0RC_0LB0RG_---0RG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LC_1LF1RD_1RE0LC_0RB0LG_---0LG_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
