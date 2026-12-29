(* SBC7_4868.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4868) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4868_00 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LD0LC_1LE1LG_1LF0LA_1RE---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_1RD0RC_1RE1RG_1RF0RA_1LE---_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4868_01 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LD0LC_1LE1LG_1LF0LD_1RE---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_1RD0RC_1RE1RG_1RF0RD_1LE---_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4868_02 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LD0LC_1RE1LG_1RG0LF_---0LE_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_1RD0RC_1LE1RG_1LG0RF_---0RE_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4868_03 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LD1RC_1LF1LE_1LD0LD_1LA1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_1RD1LC_1RF1RE_1RD0RD_1RA1LG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_4868_04 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LD1RC_1RG1LE_1LF0LF_1LB1LE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_1RD1LC_1LG1RE_1RF0RF_1RB1RE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4868_05 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LE0LD_0LC0LF_0RF0LA_1RE0LE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_1RE0RD_0RC0RF_0LF0RA_1LE0RE_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4868_06 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LE0LD_0LC1RF_0RF0LG_---1LA_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_1RE0RD_0RC1LF_0LF0RG_---1RA_1RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=- *)
Lemma sbc7_4868_07 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LF0LD_0LE1LD_0RF1LC_1RA---_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4868_08 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LF1RD_---0RE_1LC0LB_1RA0LB_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4868_09 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LF1RD_---0RE_1LC0LB_1RA0LB_0RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_4868_10 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LF1RD_---0RE_1LC0LB_1RA1RG_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4868_11 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LF1RD_---0RE_1LC0LE_1RA0LB_0RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_4868_12 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RA0RD_---1LE_1RD1LF_1RC0LB_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4868_13 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RA1LD_0RE0LG_0RF1LF_0LB---_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4868_14 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RA1LD_0RE0RE_0RF1LF_0LB---_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.
