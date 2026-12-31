(* SBC7_9651.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9651) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_9651_00 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RF_1LA1RB_0LB0LA_0RD1RB_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_9651_01 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RF_1LE0RB_0LB0LA_1LA---_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_9651_02 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RF_1LE1LB_0LB0LA_1LA---_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_9651_03 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD1RB_1LE0RA_1LC0LF_0LE1LB_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9651_04 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD1RC_1LA0RA_1LG1LF_---0LG_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LG_1LD1LC_1RA0LA_1RG1RF_---0RG_0RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9651_05 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD1RC_1LA0RC_1LG1LF_---0LG_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LG_1LD1LC_1RA0LC_1RG1RF_---0RG_0RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9651_06 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD1RE_1LC0RB_---0LF_1RA1LF_0LG0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9651_07 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD1RE_1LC0RB_---0LF_1RA1LF_0RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9651_08 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD1RE_1LC0RB_---0LF_1RA1LF_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9651_09 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD1RE_1LC0RB_---0LF_1RA1LF_1LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9651_10 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD1RE_1LC0RB_---0LF_1RA1LF_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_9651_11 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD1RF_1LE0RB_0LB0LA_1RG---_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_9651_12 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD1RF_1LE0RB_0LG0LA_1RB---_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_9651_13 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD1RF_1LE1LB_0LB0LA_1RG---_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9651_14 : ~halts (TM_from_str "1RB1LF_0LB0LC_1RD1LG_0RE---_0RF0RD_1LG1RC_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
