(* SBC7_7306.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7306) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=111 *)
Lemma sbc7_7306_00 : ~halts (TM_from_str "1RB1LB_1LC0LE_0RD1RC_1LE0RG_0RE1LF_0LA---_1RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_7306_01 : ~halts (TM_from_str "1RB1LB_1LC0LE_1RA0RD_0LB1RE_0LC1RF_0RG---_1RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7306_02 : ~halts (TM_from_str "1RB1LB_1LC0LE_1RD1RC_1LB1RF_0LA1LB_0RC0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7306_03 : ~halts (TM_from_str "1RB1LB_1LC0LE_1RD1RC_1LB1RF_0LA1LB_0RC0RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7306_04 : ~halts (TM_from_str "1RB1LB_1LC0LE_1RD1RC_1LB1RF_0LA1RE_0RC0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7306_05 : ~halts (TM_from_str "1RB1LB_1LC0LE_1RD1RC_1LB1RF_0LA1RE_0RC0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7306_06 : ~halts (TM_from_str "1RB1LB_1LC0LE_1RD1RC_1LB1RF_0LA1RE_0RC0RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_7306_07 : ~halts (TM_from_str "1RB1LB_1LC0LE_1RD1RC_1LB1RF_0LA1RE_0RC1RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_7306_08 : ~halts (TM_from_str "1RB1LB_1LC0LE_1RE0LD_0LB1LA_1RA0RF_1RE0RG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RE_1LE0RD_0RB1RA_1LA0LF_1LE0LG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=1 *)
Lemma sbc7_7306_09 : ~halts (TM_from_str "1RB1LB_1LC0LF_---0LD_1RE1RF_1LB0RG_1RD0LA_1RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1110 d1a=1 *)
Lemma sbc7_7306_10 : ~halts (TM_from_str "1RB1LB_1LC0LF_0LE0RD_0RB1RD_---1LA_1RA0LG_1RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;0] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_7306_11 : ~halts (TM_from_str "1RB1LB_1LC0LF_0RD0RD_1LB1RE_1LF0RA_1RE0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RF_0LD0LD_1RB1LE_1RF0LA_1LE0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_7306_12 : ~halts (TM_from_str "1RB1LB_1LC0LF_0RD1RC_1LE0RG_0LA---_0RE1LE_1RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_7306_13 : ~halts (TM_from_str "1RB1LB_1LC0LF_0RD1RC_1LE0RG_0LA---_0RE1LE_1RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=111 *)
Lemma sbc7_7306_14 : ~halts (TM_from_str "1RB1LB_1LC0LF_0RD1RC_1LE0RG_0LA---_0RF1LE_1RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.
