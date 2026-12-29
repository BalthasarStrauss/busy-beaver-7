(* SBC7_4901.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4901) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4901_00 : ~halts (TM_from_str "1RB0RA_1RC1LB_1LD0RB_---0LE_1LF1LE_1RC0LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1RB_1RD0LB_---0RE_1RF1RE_1LC0RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4901_01 : ~halts (TM_from_str "1RB0RA_1RC1LB_1LD0RB_---0LE_1LF1LE_1RG0LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1RB_1RD0LB_---0RE_1RF1RE_1LG0RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4901_02 : ~halts (TM_from_str "1RB0RA_1RC1LB_1LD0RB_---0LE_1LF1LF_0LA0LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1RB_1RD0LB_---0RE_1RF1RF_0RA0RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4901_03 : ~halts (TM_from_str "1RB0RA_1RC1LB_1LD0RB_---0LE_1LF1LF_0LA0LG_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1RB_1RD0LB_---0RE_1RF1RF_0RA0RG_0RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4901_04 : ~halts (TM_from_str "1RB0RA_1RC1LC_0RD0RG_0LE0RF_1LF0LC_1RA1LD_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_4901_05 : ~halts (TM_from_str "1RB0RA_1RC1LC_0RD0RG_0LE0RF_1LF0LE_1RA1LD_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4901_06 : ~halts (TM_from_str "1RB0RA_1RC1LC_0RD1RG_0LE0RF_1LF0LE_1RA1LD_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4901_07 : ~halts (TM_from_str "1RB0RA_1RC1LC_1LD0RG_1RA1LE_0LF0RD_1LD0LC_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4901_08 : ~halts (TM_from_str "1RB0RA_1RC1LC_1LD0RG_1RA1LE_0LF0RD_1LD0LF_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_4901_09 : ~halts (TM_from_str "1RB0RA_1RC1LC_1LD1RG_---1LE_1RA0LF_0LB1LD_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=101101 d1a=1011 *)
Lemma sbc7_4901_10 : ~halts (TM_from_str "1RB0RA_1RC1LC_1LD1RG_0LG1LE_1RA0LF_1LC---_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1RC_1RD1LG_0RG1RE_1LA0RF_1RC---_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=1011 *)
Lemma sbc7_4901_11 : ~halts (TM_from_str "1RB0RA_1RC1LC_1LD1RG_0LG1LE_1RA0LF_1RG---_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1RC_1RD1LG_0RG1RE_1LA0RF_1LG---_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4901_12 : ~halts (TM_from_str "1RB0RA_1RC1LC_1LD1RG_1RA1LE_0LF0RD_1LD0LF_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4901_13 : ~halts (TM_from_str "1RB0RA_1RC1LC_1LD1RG_1RA1LE_1RF0RF_1LD0LB_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4901_14 : ~halts (TM_from_str "1RB0RA_1RC1LC_1LD1RG_1RA1LE_1RF1LE_0RA0LB_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
