(* SBC7_7261.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7261) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7261_00 : ~halts (TM_from_str "1RB1LB_0LC1RG_0LF0RD_1RE1LB_1LE0RA_1LD0LC_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1LG_0RF0LD_1LE1RB_1RE0LA_1RD0RC_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7261_01 : ~halts (TM_from_str "1RB1LB_0LC1RG_0LF0RD_1RE1LB_1LF0RA_1LD0LC_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1LG_0RF0LD_1LE1RB_1RF0LA_1RD0RC_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7261_02 : ~halts (TM_from_str "1RB1LB_0LC1RG_0LF0RD_1RE1LB_1LF0RA_1LD0LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1LG_0RF0LD_1LE1RB_1RF0LA_1RD0RC_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7261_03 : ~halts (TM_from_str "1RB1LB_0LC1RG_0LF0RD_1RE1LB_1LF0RA_1LD0LC_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1LG_0RF0LD_1LE1RB_1RF0LA_1RD0RC_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_7261_04 : ~halts (TM_from_str "1RB1LB_0LC1RG_1LE0RD_0RC1LA_0LF0LD_1LA---_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1LG_1RE0LD_0LC1RA_0RF0RD_1RA---_1LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [0;1;1] [1;1;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_7261_05 : ~halts (TM_from_str "1RB1LB_0LC1RG_1LE0RD_0RC1LA_1LF0LD_1RE---_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1LG_1RE0LD_0LC1RA_1RF0RD_1LE---_1LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [0;1;1] [1;1;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_7261_06 : ~halts (TM_from_str "1RB1LB_0LC1RG_1LF0RD_0RE---_0RC1RG_0LA0RF_1RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_7261_07 : ~halts (TM_from_str "1RB1LB_0LC1RG_1LF0RD_0RE0LC_1RC1RE_0LA0LB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_7261_08 : ~halts (TM_from_str "1RB1LB_0LC1RG_1LF1RD_0RE---_1LC0RA_1RE1LG_0LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_7261_09 : ~halts (TM_from_str "1RB1LB_0LC1RG_1RE0LD_0LE0LA_1LC1LF_1LA0RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1LG_1LE0RD_0RE0RA_1RC1RF_1RA0LF_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_7261_10 : ~halts (TM_from_str "1RB1LB_0LC1RG_1RE1LD_0RA0LD_0RF0RE_1LD1RC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7261_11 : ~halts (TM_from_str "1RB1LB_0RC---_0LC0LD_0LE1RF_1RF1LG_0RG0LA_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_0RC0RD_0RE1LF_1LF1RG_0LG0RA_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7261_12 : ~halts (TM_from_str "1RB1LB_0RC---_0LD0LC_1RE1LF_0RF0LA_1LG0RG_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_0RD0RC_1LE1RF_0LF0RA_1RG0LG_0RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7261_13 : ~halts (TM_from_str "1RB1LB_0RC---_0LD0LD_0LE1RG_1RG1LF_1LD0RD_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_0RD0RD_0RE1LG_1LG1RF_1RD0LD_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7261_14 : ~halts (TM_from_str "1RB1LB_0RC---_0LD0LF_0RE0LA_1LF0RF_0LG1RD_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC---_0RD0RF_0LE0RA_1RF0LF_0RG1LD_1LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
