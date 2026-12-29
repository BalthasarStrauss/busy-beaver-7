(* SBC7_7752.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7752) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7752_00 : ~halts (TM_from_str "1RB1LC_1LA1RD_0RD1LC_1RE0LB_0RA0RF_0LC0RG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7752_01 : ~halts (TM_from_str "1RB1LC_1LA1RD_0RD1LC_1RE0LB_0RA0RF_0LC1RG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7752_02 : ~halts (TM_from_str "1RB1LC_1LA1RD_0RD1LC_1RE0LB_0RA0RF_0LE0RG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7752_03 : ~halts (TM_from_str "1RB1LC_1LA1RD_0RD1LC_1RE0LB_0RA0RF_1RB0RG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7752_04 : ~halts (TM_from_str "1RB1LC_1LA1RD_0RD1LC_1RE0LB_0RA0RF_1RD0RG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7752_05 : ~halts (TM_from_str "1RB1LC_1LA1RD_0RD1LC_1RE0LB_0RA0RF_1RE0RG_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7752_06 : ~halts (TM_from_str "1RB1LC_1LA1RD_0RD1LC_1RE0LB_0RA0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7752_07 : ~halts (TM_from_str "1RB1LC_1LA1RD_0RD1LC_1RE0LB_0RA0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0101 d1=1001 d1a=1 *)
Lemma sbc7_7752_08 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LB0LA_0RF1RE_1RA1LF_---0LG_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LD_1RB0RA_0LF1LE_1LA1RF_---0RG_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;0;0;1] [1;1;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=101 d1a=1 *)
Lemma sbc7_7752_09 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LB0LF_1RG0LE_---0RF_0RG0LA_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LD_1RB0RF_1LG0RE_---0LF_0LG0RA_1RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=101 d1a=1 *)
Lemma sbc7_7752_10 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LB0LG_1RF0LE_0RF0RE_0LF1RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LD_1RB0RG_1LF0RE_0LF0LE_0RF1LB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=101 d1a=1 *)
Lemma sbc7_7752_11 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LB0LG_1RF0LE_0RF0RE_1LA1RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LD_1RB0RG_1LF0RE_0LF0LE_1RA1LB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7752_12 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LD1LG_0LE0LC_1LA0RF_1RE1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LD_1RD1RG_0RE0RC_1RA0LF_1LE1LF_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_7752_13 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RA0RB_0RF0RE_1LF---_0LG1RA_1LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110101 d1=101101 d1a=10111 *)
Lemma sbc7_7752_14 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RD1LG_0LA1RE_0RB1RF_1RA---_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LD_1LD1RG_0RA1LE_0LB1LF_1LA---_0RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;1] [1;0;1] 15000%N. Qed.
