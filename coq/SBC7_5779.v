(* SBC7_5779.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5779) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5779_00 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1RC_1RE0LB_0RA0LB_0RE1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5779_01 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1RC_1RE0LB_0RA0LB_0RE1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5779_02 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1RC_1RE0LB_0RA0LB_0RE1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5779_03 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1RC_1RE0LB_0RA0LB_0RE1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5779_04 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1RC_1RE0LB_0RA0LB_0RE1RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5779_05 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1RC_1RE0LB_0RA0LB_0RE1RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5779_06 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1RC_1RE0LB_0RA0LB_0RE1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5779_07 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1RC_1RE0LB_0RA0LB_0RE1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111111 d1a=1 *)
Lemma sbc7_5779_08 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1RD_1LA0LG_---0RF_1RC1RA_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010 d1=011 d1a=- *)
Lemma sbc7_5779_09 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LE1LD_0RA0LE_1RA0LC_1LC1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LF_1RE1RD_0LA0RE_1LA0RC_1RC1LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010 d1=011 d1a=- *)
Lemma sbc7_5779_10 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LE1LD_1RA0LE_1RA0LC_1LC1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LF_1RE1RD_1LA0RE_1LA0RC_1RC1LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_5779_11 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LE1LD_1RA1RB_0RD0LF_1LG---_1RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LF_1RE1RD_1LA1LB_0LD0RF_1RG---_1LG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_5779_12 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LE1RD_0LD1RC_0LF0LC_0RA0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_5779_13 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LE1RD_1LE0RG_0LF0LC_0RA1LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5779_14 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LF1RD_1RE0LE_0RC1LG_0LD---_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
