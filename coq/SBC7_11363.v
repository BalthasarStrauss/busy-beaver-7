(* SBC7_11363.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11363) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11363_00 : ~halts (TM_from_str "1RB1RD_1LC0RG_1LA0LD_0LE---_1LF0RF_0LC0LE_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_1RA0RD_0RE---_1RF0LF_0RC0RE_0LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11363_01 : ~halts (TM_from_str "1RB1RD_1LC0RG_1LA0RD_1LA0LE_0LF1LB_1LA---_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_1RA0LD_1RA0RE_0RF1RB_1RA---_1RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11363_02 : ~halts (TM_from_str "1RB1RD_1LC0RG_1LA0RD_1LA0LE_0LF1LB_1LA---_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_1RA0LD_1RA0RE_0RF1RB_1RA---_1RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11363_03 : ~halts (TM_from_str "1RB1RD_1LC0RG_1LA0RD_1LA0LE_0LF1LB_1LA---_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_1RA0LD_1RA0RE_0RF1RB_1RA---_1RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_11363_04 : ~halts (TM_from_str "1RB1RD_1LC0RG_1LA1LD_1RE0RF_1LD1RA_---0LB_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11363_05 : ~halts (TM_from_str "1RB1RD_1LC0RG_1LA1LD_1RE0RF_1LD1RA_---0LB_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11363_06 : ~halts (TM_from_str "1RB1RD_1LC0RG_1LA1LD_1RE0RF_1LD1RA_---0LB_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11363_07 : ~halts (TM_from_str "1RB1RD_1LC0RG_1LA1LD_1RE1RF_1LD1RA_---0LG_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_11363_08 : ~halts (TM_from_str "1RB1RD_1LC0RG_1LA1LD_1RE1RF_1LD1RA_---1LB_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001110 d1=011110 d1a=1 *)
Lemma sbc7_11363_09 : ~halts (TM_from_str "1RB1RD_1LC0RG_1LD1RC_0LF0LE_0LF1LB_1LA---_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_1RD1LC_0RF0RE_0RF1RB_1RA---_0LC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;0] [0;1;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11363_10 : ~halts (TM_from_str "1RB1RD_1LC0RG_1LD1RC_1RF0LE_1LD1LC_---0RA_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_11363_11 : ~halts (TM_from_str "1RB1RD_1LC0RG_1LE0LD_0LB0LF_0RD1LB_1LG---_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_1RE0RD_0RB0RF_0LD1RB_1RG---_1LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_11363_12 : ~halts (TM_from_str "1RB1RD_1LC0RG_1LE0LD_0LB0RB_0LF1LE_1LA---_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_11363_13 : ~halts (TM_from_str "1RB1RD_1LC0RG_1LE0LD_0LB0RB_0LF1RC_1LA---_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11363_14 : ~halts (TM_from_str "1RB1RD_1LC0RG_1LE0LD_0RB1RF_1RC0RG_0RA---_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
