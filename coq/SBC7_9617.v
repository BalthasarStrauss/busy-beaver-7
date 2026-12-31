(* SBC7_9617.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9617) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_9617_00 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0RE_1LE0RB_0LB0LA_0RG---_0LE0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9617_01 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD1RC_1LA---_1LG1LF_1RB0LG_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD1LC_1RA---_1RG1RF_1LB0RG_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_9617_02 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD1RC_1LE0RB_0LB0LA_0RG---_0LE0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_9617_03 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD1RG_0LE---_0LC1LA_0LA0LA_1RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_9617_04 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD1RG_1LE---_0LC1LA_0LA0LA_1RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_9617_05 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD1RG_1LE---_0LC1LA_0LG0LA_1RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_9617_06 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD1RG_1LE---_0LC1LA_1LG0LA_1RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_9617_07 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD1RG_1LE0LD_0LC1LA_---0LA_0RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9617_08 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD1RG_1LE0LD_1LA1LD_0LB0RC_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_9617_09 : ~halts (TM_from_str "1RB1LE_1RC0RG_0LD---_1LE1LD_0LF0LF_1RA0LB_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LG_0RD---_1RE1RD_0RF0RF_1LA0RB_1LA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_9617_10 : ~halts (TM_from_str "1RB1LE_1RC0RG_0LD---_1LE1LD_0LF0RA_1RA0LB_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LG_0RD---_1RE1RD_0RF0LA_1LA0RB_1LA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_9617_11 : ~halts (TM_from_str "1RB1LE_1RC0RG_0LD---_1LE1LD_1RA0LF_1RA0LB_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LG_0RD---_1RE1RD_1LA0RF_1LA0RB_1LA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_9617_12 : ~halts (TM_from_str "1RB1LE_1RC0RG_0LD0RF_1LA1RD_0RF1RC_1LA0LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9617_13 : ~halts (TM_from_str "1RB1LE_1RC0RG_0LD1RE_1LA1RD_0RF1RF_0RB0LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9617_14 : ~halts (TM_from_str "1RB1LE_1RC0RG_0RD0LB_1LE1RA_0LF1RE_0LA0LA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.
