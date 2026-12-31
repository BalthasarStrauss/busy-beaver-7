(* SBC7_9893.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9893) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=101101 d1a=1011 *)
Lemma sbc7_9893_00 : ~halts (TM_from_str "1RB1LF_0RC0RE_1LD0RB_1RB---_1LF1RA_0LG1RF_0LD0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9893_01 : ~halts (TM_from_str "1RB1LF_0RC0RE_1LD0RB_1RB---_1LF1RA_0LG1RG_0LD0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9893_02 : ~halts (TM_from_str "1RB1LF_0RC0RE_1LD0RF_0LB1LC_0LA0LG_1LG1RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LE_1RD0LF_0RB1RC_0RA0RG_1RG1LD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_9893_03 : ~halts (TM_from_str "1RB1LF_0RC0RE_1LD0RF_1LE1LA_0RA0LD_0LG---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LE_1RD0LF_1RE1RA_0LA0RD_0RG---_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001010 d1a=001 *)
Lemma sbc7_9893_04 : ~halts (TM_from_str "1RB1LF_0RC0RE_1LD0RF_1LE1RA_1RB0RD_---0LG_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_9893_05 : ~halts (TM_from_str "1RB1LF_0RC0RE_1LD0RG_1LE1LA_0RA0LD_0LG---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LE_1RD0LG_1RE1RA_0LA0RD_0RG---_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_9893_06 : ~halts (TM_from_str "1RB1LF_0RC0RE_1RD---_0LD1RE_0LA0RG_0LE0RB_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LE_1LD---_0RD1LE_0RA0LG_0RE0LB_1RF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_9893_07 : ~halts (TM_from_str "1RB1LF_0RC0RE_1RD---_0LD1RE_0LA0RG_0LE0RB_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LE_1LD---_0RD1LE_0RA0LG_0RE0LB_1RF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9893_08 : ~halts (TM_from_str "1RB1LF_0RC0RE_1RD0LG_1LB0RA_0RD1RF_0LA---_1LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9893_09 : ~halts (TM_from_str "1RB1LF_0RC0RE_1RD0LG_1LB0RA_0RD1RF_0LA---_1LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_9893_10 : ~halts (TM_from_str "1RB1LF_0RC0RF_0LD---_1LE0LD_1LA1LD_1RD0RG_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LF_0RD---_1RE0RD_1RA1RD_1LD0LG_0LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_9893_11 : ~halts (TM_from_str "1RB1LF_0RC0RF_0RD0LE_1LE1RA_0RA---_0LG0LE_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9893_12 : ~halts (TM_from_str "1RB1LF_0RC0RF_0RD0RB_1LE1RA_0RA---_0LG0LE_0LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9893_13 : ~halts (TM_from_str "1RB1LF_0RC0RF_0RD0RB_1LE1RA_0RA---_0LG0LE_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9893_14 : ~halts (TM_from_str "1RB1LF_0RC0RF_0RD0RB_1LE1RA_0RA---_0LG0LE_0LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
