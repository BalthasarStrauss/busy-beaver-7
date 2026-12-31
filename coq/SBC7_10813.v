(* SBC7_10813.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10813) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_10813_00 : ~halts (TM_from_str "1RB1RC_0LA1LD_1RD0RE_1LE0RA_1RD0LF_1LE1LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10813_01 : ~halts (TM_from_str "1RB1RC_0LA1LD_1RD1RE_1LE0RA_1RC0LF_---0LG_1LE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10813_02 : ~halts (TM_from_str "1RB1RC_0LA1LD_1RD1RE_1LE0RA_1RC0LF_---0LG_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10813_03 : ~halts (TM_from_str "1RB1RC_0LA1LD_1RD1RF_0LE0RA_1LF1RE_1RC0LG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_10813_04 : ~halts (TM_from_str "1RB1RC_0LA1LE_0LD---_1LG0RE_1RF0LD_1LG1RA_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RE_0RD---_1RG0LE_1LF0RD_1RG1LA_1RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10813_05 : ~halts (TM_from_str "1RB1RC_0LA1LE_0RD1RE_1LE1RA_0LF0RG_1RC0LC_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10813_06 : ~halts (TM_from_str "1RB1RC_0LA1LE_1LD---_1LG1LA_0LG0RF_0RD1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RE_1RD---_1RG1RA_0RG0LF_0LD1LF_0RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10813_07 : ~halts (TM_from_str "1RB1RC_0LA1LE_1LD0RA_---1LE_1LF0RA_1RC1LG_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RE_1RD0LA_---1RE_1RF0LA_1LC1RG_0RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10813_08 : ~halts (TM_from_str "1RB1RC_0LA1LE_1LD0RA_---1LE_1LF0RA_1RE1LG_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RE_1RD0LA_---1RE_1RF0LA_1LE1RG_0RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10813_09 : ~halts (TM_from_str "1RB1RC_0LA1LE_1RD---_1RE0LG_1RF0RE_1LD0RA_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10813_10 : ~halts (TM_from_str "1RB1RC_0LA1LE_1RD---_1RE0LG_1RF0RE_1LG0RA_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10813_11 : ~halts (TM_from_str "1RB1RC_0LA1LE_1RD0LE_1LC0RA_1LC1RF_0LC0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10813_12 : ~halts (TM_from_str "1RB1RC_0LA1LF_0LD0LF_1LB0RE_1RD1RE_1LC1LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RF_0RD0RF_1RB0LE_1LD1LE_1RC1RG_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10813_13 : ~halts (TM_from_str "1RB1RC_0LA1LF_1LD0RA_1LE1LD_1RC1LF_0LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RF_1RD0LA_1RE1RD_1LC1RF_0RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10813_14 : ~halts (TM_from_str "1RB1RC_0LA1LF_1RD---_1LE0RA_1RF0LE_0LG0RF_0RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.
