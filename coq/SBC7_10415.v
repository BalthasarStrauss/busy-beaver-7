(* SBC7_10415.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10415) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10415_00 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0LD_1LE0RF_0LA0LF_0RB1LG_0RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10415_01 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0LD_1LE0RF_0LA0LF_0RB1RE_0RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10415_02 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0LG_0RE0LE_1RF0RB_1RG0LA_0LF1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_10415_03 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0RB_0RE0LE_1LF0RG_0LG0LE_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_10415_04 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0RB_0RE1RC_1LF0RG_0LG0LE_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_10415_05 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0RB_1LE0RA_0LA0LF_1LE0LA_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_10415_06 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0RB_1LE0RA_0LA0LF_1LE0LA_0RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [0;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110110 d1=110111 d1a=11 *)
Lemma sbc7_10415_07 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0RB_1LE0RA_1RA0LF_1LE0LA_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;0] [1;1;0;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10415_08 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0RE_1RE0LA_0RF0LB_1LC0RB_1RF1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10415_09 : ~halts (TM_from_str "1RB1LG_1RC---_1RD1LC_1LE1RF_0RC0LD_1RG0RD_1RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000000 d1=001000 d1a=1 *)
Lemma sbc7_10415_10 : ~halts (TM_from_str "1RB1LG_1RC---_1RD1RA_1RE0LF_1LD0RG_1LG0LD_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_1LD1LA_1LE0RF_1RD0LG_1RG0RD_1RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0;0;0] [0;0;1;0;0;0] [1;1;1;1;1;1] [1] [0;0;0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000000 d1=001000 d1a=1 *)
Lemma sbc7_10415_11 : ~halts (TM_from_str "1RB1LG_1RC---_1RD1RA_1RE0LF_1LD0RG_1LG0LD_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_1LD1LA_1LE0RF_1RD0LG_1RG0RD_1RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0;0;0] [0;0;1;0;0;0] [1;1;1;1;1;1] [1] [0;0;0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=11111 *)
Lemma sbc7_10415_12 : ~halts (TM_from_str "1RB1LG_1RC---_1RD1RE_1LC0RA_1RC0RF_1LD0LF_0LG1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10415_13 : ~halts (TM_from_str "1RB1LG_1RC---_1RD1RE_1LC0RB_0RC0RF_0LG0RC_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10415_14 : ~halts (TM_from_str "1RB1LG_1RC---_1RD1RE_1LC0RB_0RC0RF_1LG0RC_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
