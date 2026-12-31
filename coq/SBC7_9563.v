(* SBC7_9563.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9563) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_9563_00 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD0RF_1LE1RA_0LB0LG_1RC---_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_9563_01 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD0RF_1LE1RA_0LB0LG_1RC---_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_9563_02 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD0RF_1LE1RA_0LB0LG_1RC---_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_9563_03 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD0RF_1LE1RA_0LB0LG_1RC---_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_9563_04 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD0RF_1LE1RA_0LB1LG_0RE---_0RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_9563_05 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD0RF_1LE1RA_0LB1LG_1RC---_0RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_9563_06 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD1RF_1LD1RB_0LA1LC_0LG0RG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_9563_07 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD1RF_1LE1RB_0LA1LC_0LG0RG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_9563_08 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD1RF_1LE1RB_0LA1LC_0RD0RG_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_9563_09 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD1RF_1LE1RB_0LA1LF_0RD1RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=101101 d1a=1011 *)
Lemma sbc7_9563_10 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD0RE_0LC---_1LF0RG_1LB0LF_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RA_1LD0LE_0RC---_1RF0LG_1RB0RF_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9563_11 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD1RF_0LA1LD_1RC0LB_1RE0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9563_12 : ~halts (TM_from_str "1RB1LE_1RC0LB_1RD1LC_1LE1RF_1LG0LA_1RE0RD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9563_13 : ~halts (TM_from_str "1RB1LE_1RC0LB_1RD1RF_0LA1LD_0RC0LB_0RA0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=0111 *)
Lemma sbc7_9563_14 : ~halts (TM_from_str "1RB1LE_1RC0LC_0LD1RF_---1RE_1LE0LF_0RG1LG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] [0;1;1;1] [1;0] 15000%N. Qed.
