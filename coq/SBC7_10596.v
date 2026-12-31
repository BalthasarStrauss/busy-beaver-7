(* SBC7_10596.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10596) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=101111 d1=111111 d1a=1111 *)
Lemma sbc7_10596_00 : ~halts (TM_from_str "1RB1RA_1RC1RB_1RD1RG_1RE0LF_1LF1RA_0LB1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A B (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=1 *)
Lemma sbc7_10596_01 : ~halts (TM_from_str "1RB1RA_1RC1RC_1LD0RF_0LF1LE_0LC0LD_0RB1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LC_1RD0LF_0RF1RE_0RC0RD_0LB1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [0;1;1;1] [1;1;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=1 *)
Lemma sbc7_10596_02 : ~halts (TM_from_str "1RB1RA_1RC1RC_1LD0RF_1LF1LE_0LC0LD_0RB1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LC_1RD0LF_1RF1RE_0RC0RD_0LB1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [0;1;1;1] [1;1;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_10596_03 : ~halts (TM_from_str "1RB1RA_1RC1RC_1RD1RE_1LC1LF_0RA0LD_---1LG_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_10596_04 : ~halts (TM_from_str "1RB1RA_1RC1RD_0LB0RC_1RE---_1LF0RB_1RF0LG_0LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10596_05 : ~halts (TM_from_str "1RB1RA_1RC1RD_0LB1RC_1RE---_1LF0RB_1RF0LG_0LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_10596_06 : ~halts (TM_from_str "1RB1RA_1RC1RD_0LB1RD_1RE---_1LF0RB_1RF0LG_0LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_10596_07 : ~halts (TM_from_str "1RB1RA_1RC1RD_0LB1RD_1RE---_1LF0RB_1RF0LG_1LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_10596_08 : ~halts (TM_from_str "1RB1RA_1RC1RD_0LC1RD_1RE---_1LF0RB_1RF0LG_0LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_10596_09 : ~halts (TM_from_str "1RB1RA_1RC1RD_0LC1RD_1RE---_1LF0RB_1RF0LG_1LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011 d1=111 d1a=- *)
Lemma sbc7_10596_10 : ~halts (TM_from_str "1RB1RA_1RC1RD_1LB0LB_0RA0RE_1LE0LF_---0LG_1LA1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1] [1;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011 d1=111 d1a=- *)
Lemma sbc7_10596_11 : ~halts (TM_from_str "1RB1RA_1RC1RD_1LB0RA_0RA0RE_1LE0LF_---0LG_1LA1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1] [1;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10596_12 : ~halts (TM_from_str "1RB1RA_1RC1RD_1LB1RE_---0LC_0LF0RG_0LA1LF_1RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10596_13 : ~halts (TM_from_str "1RB1RA_1RC1RD_1LB1RF_---0LE_0LA1LE_0LA0RG_1RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10596_14 : ~halts (TM_from_str "1RB1RA_1RC1RD_1LB1RF_---0LE_0LA1LE_0LE0RG_1RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
