(* SBC7_954.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 954) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011011 d1=111011 d1a=1 *)
Lemma sbc7_954_00 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RF_0RD0LE_0RG0LF_1RA1LE_0LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [1;1;1;0;1;1] [0;0;1;0;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_954_01 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RF_1LE0LD_0LF0LG_1RG0RE_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD0LF_1RE0RD_0RF0RG_1LG0LE_1LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_954_02 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RF_1LE0LD_0LF0LG_1RG1RB_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD0LF_1RE0RD_0RF0RG_1LG1LB_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_954_03 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RF_1LE0LD_0LF0LG_1RG1RB_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD0LF_1RE0RD_0RF0RG_1LG1LB_1LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_954_04 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RF_1LE0LD_0LF0LG_1RG1RG_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD0LF_1RE0RD_0RF0RG_1LG1LG_1LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_954_05 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RG_0LC0LE_1RB0LF_1LE1LA_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD0LG_0RC0RE_1LB0RF_1RE1RA_1RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_954_06 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RG_1LE0LE_0LF0LD_1LG0RB_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD0LG_1RE0RE_0RF0RD_1RG0LB_1LB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [1;0;1;1;1;0] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_954_07 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RG_1LF0LE_1RA0LC_0RD1RC_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_954_08 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RG_1LF0LE_1RA0LC_1RF1RC_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=111111 d1a=1111 *)
Lemma sbc7_954_09 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RG_1RF0LE_1RD1LC_1RB1RD_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_954_10 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RC_0LF1LE_0RG0LD_1LA0LE_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LC_0RF1RE_0LG0RD_1RA0RE_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_954_11 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RC_0LF1LE_0RG0LD_1LA0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LC_0RF1RE_0LG0RD_1RA0LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_954_12 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RC_0LF1LE_0RG0LD_1LA0RA_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LC_0RF1RE_0LG0RD_1RA0LA_0RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_954_13 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RC_0LF1LE_0RG0LD_1LA0RA_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LC_0RF1RE_0LG0RD_1RA0LA_1RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_954_14 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RC_0LF1LE_0RG0LD_1LA0RG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LC_0RF1RE_0LG0RD_1RA0LG_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
