(* SBC7_6943.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6943) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6943_00 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RD0RG_0RE0LE_1LF---_1LC1LA_0RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6943_01 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RD0RG_0RE0LE_1LF---_1LC1RA_0RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_6943_02 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RD1RD_0RE0RB_1LF0RG_1LE1LD_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6943_03 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RD1RE_1LE0RG_0LF---_1RG0LC_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6943_04 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RD1RE_1LE0RG_0LF---_1RG0LC_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6943_05 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RD1RE_1LE0RG_0LF---_1RG0LC_0RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_6943_06 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RD1RF_1RE0LD_0LF1RG_0RC1LE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_6943_07 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD0RG_1LE0RE_0RB0LF_1LE1LD_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_6943_08 : ~halts (TM_from_str "1RB1LA_0LB0RC_0LD0RA_1RE1LF_1LE1LD_1LG---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB0LC_0RD0LA_1LE1RF_1RE1RD_1RG---_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6943_09 : ~halts (TM_from_str "1RB1LA_0LB0RC_0RD1LB_1LE1RA_0LF---_0LG0LE_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB0LC_0LD1RB_1RE1LA_0RF---_0RG0RE_1LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_6943_10 : ~halts (TM_from_str "1RB1LA_0LB0RC_1LD0RA_0LE1LF_1RC0RD_1LG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB0LC_1RD0LA_0RE1RF_1LC0LD_1RG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_6943_11 : ~halts (TM_from_str "1RB1LA_0LB0RC_1LD0RA_0LE1LF_1RC1RC_1LG---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB0LC_1RD0LA_0RE1RF_1LC1LC_1RG---_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_6943_12 : ~halts (TM_from_str "1RB1LA_0LB0RC_1LD0RA_0LE1LF_1RC1RC_1LG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB0LC_1RD0LA_0RE1RF_1LC1LC_1RG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_6943_13 : ~halts (TM_from_str "1RB1LA_0LB0RC_1LD0RA_0LE1LF_1RD1RC_1LG---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB0LC_1RD0LA_0RE1RF_1LD1LC_1RG---_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_6943_14 : ~halts (TM_from_str "1RB1LA_0LB0RC_1LD0RA_0LE1LF_1RD1RC_1LG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB0LC_1RD0LA_0RE1RF_1LD1LC_1RG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.
