(* SBC7_3376.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3376) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_3376_00 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD---_1LA0LC_1LF1LF_1LD0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_0RD---_1RA0RC_1RF1RF_1RD0LG_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_3376_01 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD---_1LA0LC_1LF1LF_1LD0RG_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_0RD---_1RA0RC_1RF1RF_1RD0LG_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_3376_02 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD---_1LA0LD_1LF1LF_1LD1RG_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_0RD---_1RA0RD_1RF1RF_1RD1LG_1LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=- *)
Lemma sbc7_3376_03 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD---_1LA0LG_1LD0RA_1RG0RA_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LF_0RD---_1RA0RG_1RD0LA_1LG0LA_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_3376_04 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD---_1LA0RB_0LD1LD_1RA0RG_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_3376_05 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD---_1LA0RD_0LD1LD_1RA0RG_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_3376_06 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD---_1LA0RD_0LD1LG_1RA0RG_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_3376_07 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD---_1LA0RG_0LD1LD_1RA0RG_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_3376_08 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD---_1LA0RG_0LD1LD_1RA0RG_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_3376_09 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD---_1LA0RG_0LD1LD_1RA1RE_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_3376_10 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD---_1LA0RG_0LD1LG_1RA0RG_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_3376_11 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0RC_1LA1RB_0LD0RA_0RG---_1RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_3376_12 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0RC_1LA1RD_0LD0RA_0RG---_1LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_3376_13 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0RC_1LA1RD_0LD0RA_0RG---_1RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_3376_14 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD0RC_1LA1RD_0LD0RA_0RG---_1RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.
