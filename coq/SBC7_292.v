(* SBC7_292.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 292) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_292_00 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RG_0LE0RF_1RF0LB_0RC1RA_0RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_292_01 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RG_0LE0RF_1RF1LD_0RC1LA_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_292_02 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RG_0LE1LB_0RE1LF_1LB0LA_0RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD1LG_0RE1RB_0LE1RF_1RB0RA_0LC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_292_03 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RG_0LE1LB_0RF1LF_1LB0LA_0RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RB_1RD1LG_0RE1RB_0LF1RF_1RB0RA_0LC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_292_04 : ~halts (TM_from_str "1RB---_0RC0LB_1RD0RB_0RE0RA_0LF1LA_1LG0LD_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_292_05 : ~halts (TM_from_str "1RB---_0RC0LB_1RD0RB_0RE0RA_0LF1LA_1LG0LF_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_292_06 : ~halts (TM_from_str "1RB---_0RC0LB_1RD0RB_0RE0RA_0LF1LA_1LG1LA_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0010 d1a=1 *)
Lemma sbc7_292_07 : ~halts (TM_from_str "1RB---_0RC0LB_1RD0RC_1LE0LG_0LG0LF_1LD0RG_0LA1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0010 d1a=1 *)
Lemma sbc7_292_08 : ~halts (TM_from_str "1RB---_0RC0LB_1RD0RC_1LE0LG_0LG0LF_1LD1RB_0LA1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_292_09 : ~halts (TM_from_str "1RB---_0RC0LB_1RD0RC_1RE0LB_1LF1RA_1LG0LF_1LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_292_10 : ~halts (TM_from_str "1RB---_0RC0LB_1RD0RC_1RE0LB_1LF1RA_1LG0LF_1LC1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_292_11 : ~halts (TM_from_str "1RB---_0RC0LB_1RD0RC_1RE1LG_1LF1RA_1LG0LF_1LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=001110 d1a=- *)
Lemma sbc7_292_12 : ~halts (TM_from_str "1RB---_0RC0LB_1RD0RD_1RE0RC_1LF1RB_1LG0LF_1LA1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1001 d1a=- *)
Lemma sbc7_292_13 : ~halts (TM_from_str "1RB---_0RC0LC_0LC1LD_1RE0LG_1RF0RE_1RB0RD_1LC0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1001 d1a=- *)
Lemma sbc7_292_14 : ~halts (TM_from_str "1RB---_0RC0LC_0LC1LD_1RE0LG_1RF0RE_1RB0RD_1LC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
