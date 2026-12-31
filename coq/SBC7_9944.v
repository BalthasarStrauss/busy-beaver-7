(* SBC7_9944.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9944) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_9944_00 : ~halts (TM_from_str "1RB1LF_0RC1RG_1LD1RE_1LC---_1RB0LA_0LA1LB_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=101011 d1a=10101 *)
Lemma sbc7_9944_01 : ~halts (TM_from_str "1RB1LF_0RC1RG_1RD---_1RE0RC_1RF0RB_0LG0LG_0LA1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;0;1;0;1;1] [0;1;0;0;1;0] [1;0;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=011010 d1a=- *)
Lemma sbc7_9944_02 : ~halts (TM_from_str "1RB1LF_0RC1RG_1RD0RB_1LE---_0LA0RA_1LD1LG_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LG_1LD0LB_1RE---_0RA0LA_1RD1RG_0LE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;1] [0;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9944_03 : ~halts (TM_from_str "1RB1LF_1LB0LC_1RD0LA_0RE1LG_0LA1RC_0LC0RD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9944_04 : ~halts (TM_from_str "1RB1LF_1LB0LC_1RD0LA_0RE1LG_0LA1RC_0RC0RD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9944_05 : ~halts (TM_from_str "1RB1LF_1LB0LC_1RD0LA_0RE1LG_1LF1RC_0LC0RD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9944_06 : ~halts (TM_from_str "1RB1LF_1LB0LC_1RD0LA_0RE1LG_1LF1RC_0RC0RD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9944_07 : ~halts (TM_from_str "1RB1LF_1LB0LC_1RD1LE_0RE0LG_0LA1RD_0RD---_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RB0RC_1LD1RE_0LE0RG_0RA1LD_0LD---_0RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9944_08 : ~halts (TM_from_str "1RB1LF_1LB0RC_0RD0LD_0RE0LB_1LF1RG_0LG---_1RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_9944_09 : ~halts (TM_from_str "1RB1LF_1LB0RC_1RB1RD_1RE0LA_1LD0RB_1LG---_1LD1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_9944_10 : ~halts (TM_from_str "1RB1LF_1LB1LC_0LD0RA_1LE---_1LF0RF_1RG0LC_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RB1RC_0RD0LA_1RE---_1RF0LF_1LG0RC_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_9944_11 : ~halts (TM_from_str "1RB1LF_1LB1LC_0LD0RA_1LE---_1LF0RF_1RG0LC_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RB1RC_0RD0LA_1RE---_1RF0LF_1LG0RC_0LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_9944_12 : ~halts (TM_from_str "1RB1LF_1LB1LC_0LD1RG_1LE---_1LF0RF_0LG0LC_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RB1RC_0RD1LG_1RE---_1RF0LF_0RG0RC_0LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9944_13 : ~halts (TM_from_str "1RB1LF_1LB1LC_1RD0LE_1LE1RE_0RC1LA_0LC0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RB1RC_1LD0RE_1RE1LE_0LC1RA_0RC0RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9944_14 : ~halts (TM_from_str "1RB1LF_1LB1RC_---0RD_1LE0RE_0LA1RB_0LG1LE_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RB1LC_---0LD_1RE0LE_0RA1LB_0RG1RE_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
