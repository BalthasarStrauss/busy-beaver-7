(* SBC7_7300.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7300) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_7300_00 : ~halts (TM_from_str "1RB1LB_0RC1RG_0LD1RE_1LA0LE_0RF0RF_1LC0RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7300_01 : ~halts (TM_from_str "1RB1LB_0RC1RG_1LD0LF_0LE1LD_1RA0RB_1LC---_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7300_02 : ~halts (TM_from_str "1RB1LB_0RC1RG_1LD0RA_0LE1LG_0RA0LF_1LG---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1LG_1RD0LA_0RE1RG_0LA0RF_1RG---_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7300_03 : ~halts (TM_from_str "1RB1LB_0RC1RG_1LD0RA_0LE1LG_0RA0LF_1RG---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1LG_1RD0LA_0RE1RG_0LA0RF_1LG---_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7300_04 : ~halts (TM_from_str "1RB1LB_0RC1RG_1LD0RA_0LE1LG_1LB0LF_1LG---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1LG_1RD0LA_0RE1RG_1RB0RF_1RG---_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7300_05 : ~halts (TM_from_str "1RB1LB_0RC1RG_1LD0RA_0LE1LG_1RF0LF_1LG---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1LG_1RD0LA_0RE1RG_1LF0RF_1RG---_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7300_06 : ~halts (TM_from_str "1RB1LB_0RC1RG_1LD0RA_0LE1LG_1RF0LF_1RG---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1LG_1RD0LA_0RE1RG_1LF0RF_1LG---_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100000 d1=100010 d1a=10001 *)
Lemma sbc7_7300_07 : ~halts (TM_from_str "1RB1LB_0RC1RG_1LD0RA_0LE1RD_1LF0LD_1RB0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1LG_1RD0LA_0RE1LD_1RF0RD_1LB0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;0;1;0] [1;0;0;1;0;0] [1;0;0;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7300_08 : ~halts (TM_from_str "1RB1LB_0RC1RG_1LD1RE_0LE1RA_0RF1LD_0LA0RB_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7300_09 : ~halts (TM_from_str "1RB1LB_1LA0RC_1RF0RD_0RG0LE_0LF---_1RD0LD_1LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=111110 d1a=11111 *)
Lemma sbc7_7300_10 : ~halts (TM_from_str "1RB1LB_1LA1LC_0LG0RD_1RB1RE_---1RF_0RD0LE_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RA1RC_0RG0LD_1LB1LE_---1LF_0LD0RE_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;0;0;0] [1;1;1;1;1;0] [0;1;1;0;1;1] [1;1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=111110 d1a=11111 *)
Lemma sbc7_7300_11 : ~halts (TM_from_str "1RB1LB_1LA1LC_0LG0RD_1RB1RE_---1RF_0RD0RD_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RA1RC_0RG0LD_1LB1LE_---1LF_0LD0LD_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;0;0;0] [1;1;1;1;1;0] [0;1;1;0;1;1] [1;1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=111101 d1a=1111 *)
Lemma sbc7_7300_12 : ~halts (TM_from_str "1RB1LB_1LA1LC_0LG0RD_1RB1RE_---1RF_1LE0RD_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RA1RC_0RG0LD_1LB1LE_---1LF_1RE0LD_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;0;0;1] [1;1;1;1;0;1] [1;0;1;1;0;1] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7300_13 : ~halts (TM_from_str "1RB1LB_1LA1LC_1LF1RD_0RE1LE_0RC0RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RA1RC_1RF1LD_0LE1RE_0LC0LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7300_14 : ~halts (TM_from_str "1RB1LB_1LA1LC_1LF1RD_0RE1LE_0RC0RD_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RA1RC_1RF1LD_0LE1RE_0LC0LD_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
