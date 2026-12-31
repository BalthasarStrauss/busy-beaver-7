(* SBC7_10403.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10403) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10403_00 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LA0LC_1LE0RA_1RA0LF_---0RC_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LD_1RA0RC_1RE0LA_1LA0RF_---0LC_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_10403_01 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LA0LC_1LE0RA_1RE1LF_---1RB_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LD_1RA0RC_1RE0LA_1LE1RF_---1LB_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D A C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_10403_02 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LD1LD_0LE0RF_1LA1LB_0RB1RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LD_1RD1RD_0RE0LF_1RA1RB_0LB1LE_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_10403_03 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LF1LA_1LC1RE_0RD0RB_---0RG_1LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_10403_04 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LF1LA_1LC1RE_0RD0RB_---0RG_1RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_10403_05 : ~halts (TM_from_str "1RB1LG_1LC1RD_1RB1LC_0RC1RE_0LF0RB_0LA0LA_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_10403_06 : ~halts (TM_from_str "1RB1LG_1LC1RD_1RB1LC_0RC1RE_0LF0RB_0LC0LA_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_10403_07 : ~halts (TM_from_str "1RB1LG_1LC1RD_1RB1LC_0RC1RE_0LF0RB_0RE0LA_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_10403_08 : ~halts (TM_from_str "1RB1LG_1LC1RD_1RB1LC_0RC1RE_0LF0RB_1LB0LA_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_10403_09 : ~halts (TM_from_str "1RB1LG_1LC1RD_1RB1LC_0RC1RE_0LF0RB_1RD0LA_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_10403_10 : ~halts (TM_from_str "1RB1LG_1LC1RD_1RB1LC_0RC1RE_0LF0RB_1RG0LA_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10403_11 : ~halts (TM_from_str "1RB1LG_1LC1RD_1RB1LC_1RE0RB_0RF0RF_1RG---_0LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10403_12 : ~halts (TM_from_str "1RB1LG_1LC1RD_1RB1LC_1RE0RB_0RF1RF_1RG---_0LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10403_13 : ~halts (TM_from_str "1RB1LG_1LC1RD_1RB1LC_1RE0RB_1RF0RF_1RG---_0LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10403_14 : ~halts (TM_from_str "1RB1LG_1LC1RD_1RB1LC_1RE0RB_1RF1RF_1RG---_0LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
