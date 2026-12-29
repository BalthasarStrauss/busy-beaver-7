(* SBC7_4904.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4904) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4904_00 : ~halts (TM_from_str "1RB0RA_1RC1RA_1LD1RE_1RB0LE_1LA0LF_0LG0RF_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4904_01 : ~halts (TM_from_str "1RB0RA_1RC1RA_1LD1RE_1RB0LE_1LA0LF_1LG1LD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4904_02 : ~halts (TM_from_str "1RB0RA_1RC1RC_0LD0RF_1LF0LE_---0RF_1RG1LC_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4904_03 : ~halts (TM_from_str "1RB0RA_1RC1RC_0LD0RF_1LF0LE_---1RF_1RG1LC_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4904_04 : ~halts (TM_from_str "1RB0RA_1RC1RC_0LD0RG_1LG1RE_0RF---_1RD0LD_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4904_05 : ~halts (TM_from_str "1RB0RA_1RC1RC_0RD0RF_0LE---_1LF0LE_1RA1LG_1RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4904_06 : ~halts (TM_from_str "1RB0RA_1RC1RC_0RD0RF_0LE---_1LF0LE_1RA1LG_1RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4904_07 : ~halts (TM_from_str "1RB0RA_1RC1RC_0RD0RF_0LE0RG_1LF0LE_1RA0LD_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4904_08 : ~halts (TM_from_str "1RB0RA_1RC1RC_0RD0RF_0LE1RG_1LF0LE_1RA0LD_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4904_09 : ~halts (TM_from_str "1RB0RA_1RC1RC_0RD0RG_0LE0LE_1LF1RC_1RA1LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4904_10 : ~halts (TM_from_str "1RB0RA_1RC1RC_0RD0RG_0RE---_1RF0LF_1LG0LF_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4904_11 : ~halts (TM_from_str "1RB0RA_1RC1RC_1LD0RG_---1LE_1RA0LF_0LB0LG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4904_12 : ~halts (TM_from_str "1RB0RA_1RC1RC_1LD0RG_---1LE_1RA1LF_1LB0LG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4904_13 : ~halts (TM_from_str "1RB0RA_1RC1RC_1LD0RG_1RA0LE_1RD0LF_0LB1LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4904_14 : ~halts (TM_from_str "1RB0RA_1RC1RC_1RD1LA_1LE1RD_0LC1LF_0LG0LE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LC_1LD1RA_1RE1LD_0RC1RF_0RG0RE_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
