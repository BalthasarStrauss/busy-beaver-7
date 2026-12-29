(* SBC7_2860.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2860) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_2860_00 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RG_---0LE_1RB0LF_1LE1LA_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LG_---0RE_1LB0RF_1RE1RA_1LB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_2860_01 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD0LG_1LE0RA_1LC0LF_0LE1LB_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=010010 d1a=- *)
Lemma sbc7_2860_02 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD0RB_0LE0RA_1LF1LE_0LA0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD0LB_0RE0LA_1RF1RE_0RA0RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2860_03 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1LC_1LE1RF_0LG1LB_1RE0RD_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_2860_04 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1RB_0LE0RA_1LF1RE_1RE0LG_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=11111 *)
Lemma sbc7_2860_05 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1RB_0LE1LC_1LF1RE_1RE0LG_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_2860_06 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1RB_1LE0RA_1LC0LF_0LG1LB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_2860_07 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1RB_1LE0RA_1LC0LF_0LG1LB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=11 *)
Lemma sbc7_2860_08 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1RB_1LE0RA_1LG0LF_---1LB_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=11 *)
Lemma sbc7_2860_09 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1RB_1LE0RA_1LG0LF_---1LB_0LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_2860_10 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1RB_1LE1LC_1LC0LF_0LG1LB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_2860_11 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1RB_1LE1LC_1LC0LF_0LG1LB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_2860_12 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1RB_1LE1LC_1LC0LF_1LG1LB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=11 *)
Lemma sbc7_2860_13 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1RB_1LE1LC_1LG0LF_---1LB_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=11 *)
Lemma sbc7_2860_14 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1RB_1LE1LC_1LG0LF_---1LB_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;0;1] 15000%N. Qed.
