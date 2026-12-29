(* SBC7_1582.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1582) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=011 d1a=011 *)
Lemma sbc7_1582_00 : ~halts (TM_from_str "1RB0LB_1LA1RC_1RD0RE_1LA1LD_0RA0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [0;1;1] [1;1;1] [0;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=011 d1a=011 *)
Lemma sbc7_1582_01 : ~halts (TM_from_str "1RB0LB_1LA1RC_1RD0RE_1LA1LD_0RA0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [0;1;1] [1;1;1] [0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=111 d1a=111 *)
Lemma sbc7_1582_02 : ~halts (TM_from_str "1RB0LB_1LA1RC_1RD1LC_---1RE_0LC1RF_0RA0RG_1RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0] [1;1;1] [1;1;1] [1;1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_1582_03 : ~halts (TM_from_str "1RB0LB_1LA1RC_1RD1LC_1LG1RE_0LC1RF_0RA0RD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1582_04 : ~halts (TM_from_str "1RB0LB_1LA1RC_1RD1RE_1LA1LD_0RA0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1582_05 : ~halts (TM_from_str "1RB0LB_1LB0LC_0LD1LE_1RE1LF_0RF---_1LG0RC_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RB0RC_0RD1RE_1LE1RF_0LF---_1RG0LC_0RD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1582_06 : ~halts (TM_from_str "1RB0LB_1LB0LC_1LD1RF_0LE0RA_1LF0RG_1RD0LG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1582_07 : ~halts (TM_from_str "1RB0LB_1LB0LC_1RD0LA_0RE0RD_0LA1RF_1RG---_1RC1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1582_08 : ~halts (TM_from_str "1RB0LB_1LB0LC_1RD0LA_0RE1RC_0LA1RF_0RG---_1LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1582_09 : ~halts (TM_from_str "1RB0LB_1LB1LC_0LD1LC_1RD1RE_0RA0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1582_10 : ~halts (TM_from_str "1RB0LB_1LB1LC_0LD1LC_1RE1RF_1RD---_0RA0RG_1RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1582_11 : ~halts (TM_from_str "1RB0LB_1LB1RC_0LD1LC_1RE1RF_1RD---_0RA0RG_1RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001111 d1=101111 d1a=1 *)
Lemma sbc7_1582_12 : ~halts (TM_from_str "1RB0LB_1LB1RC_1RG1LD_---1LE_0LF0LA_1LC0RC_0RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RB1LC_1LG1RD_---1RE_0RF0RA_1RC0LC_0LB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;1] [1;0;1;1;1;1] [0;1;1;0;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1582_13 : ~halts (TM_from_str "1RB0LB_1LC---_---1LD_0LE1LD_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1582_14 : ~halts (TM_from_str "1RB0LB_1LC---_---1RD_0LE1LD_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
