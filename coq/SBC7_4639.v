(* SBC7_4639.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4639) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_4639_00 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD---_1LE0LC_1RB0LF_1LG0RA_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LG_0RD---_1RE0RC_1LB0RF_1RG0LA_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_4639_01 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD---_1LE0LC_1RB0LF_1LG0RE_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LG_0RD---_1RE0RC_1LB0RF_1RG0LE_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_4639_02 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD0LB_1LE0RA_1LG1LF_1LC---_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LG_0RD0RB_1RE0LA_1RG1RF_1RC---_1LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_4639_03 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD0LB_1LE0RA_1LG1LF_1LC---_1RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LG_0RD0RB_1RE0LA_1RG1RF_1RC---_1LD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_4639_04 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD0LD_1LE0RA_1LG1LF_1LC---_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LG_0RD0RD_1RE0LA_1RG1RF_1RC---_1LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_4639_05 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD0LD_1LE0RA_1LG1LF_1LC---_1RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LG_0RD0RD_1RE0LA_1RG1RF_1RC---_1LD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_4639_06 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD1LF_1LE---_1LF0LB_0LA0LC_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LG_0RD1RF_1RE---_1RF0RB_0RA0RC_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_4639_07 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD1LF_1LE---_1LF0LD_0LA0LC_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LG_0RD1RF_1RE---_1RF0RD_0RA0RC_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_4639_08 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD1RG_1LE---_0LF1LE_1LB0LD_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LG_0RD1LG_1RE---_0RF1RE_1RB0RD_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100111 d1=100110 d1a=10011 *)
Lemma sbc7_4639_09 : ~halts (TM_from_str "1RB0RA_0RC0RG_0RD0RB_1LE1LF_1LF---_0LG0LC_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LG_0LD0LB_1RE1RF_1RF---_0RG0RC_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;1] [1;0;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111001 d1=101001 d1a=1 *)
Lemma sbc7_4639_10 : ~halts (TM_from_str "1RB0RA_0RC0RG_0RD0RB_1LE1LF_1LF---_0LG1LE_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LG_0LD0LB_1RE1RF_1RF---_0RG1RE_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4639_11 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LB1LD_1LE1RE_0LF0LF_1RA1LD_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4639_12 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LB1RD_0LE0LE_1RA1LF_1LD0LB_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4639_13 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LB1RD_0LE0LE_1RA1LF_1LD1LB_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4639_14 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LB1RD_0LE0LE_1RA1LF_1LD1RD_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.
