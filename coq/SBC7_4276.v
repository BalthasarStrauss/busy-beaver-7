(* SBC7_4276.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4276) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=010 d1=011 d1a=- *)
Lemma sbc7_4276_00 : ~halts (TM_from_str "1RB0LG_0LC0RA_1LF1RD_1RE---_0LF1RC_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LA_1RF1LD_1LE---_0RF1LC_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_4276_01 : ~halts (TM_from_str "1RB0LG_0LC0RA_1LF1RD_1RE---_1LF1RC_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LA_1RF1LD_1LE---_1RF1LC_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4276_02 : ~halts (TM_from_str "1RB0LG_0LC0RA_1RB0LD_1RE1LB_0RF---_0RG0RE_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_4276_03 : ~halts (TM_from_str "1RB0LG_0LC0RA_1RB0LD_1RE1RG_0RF---_0RG0RE_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_4276_04 : ~halts (TM_from_str "1RB0LG_0LC0RA_1RD0RC_1LE0RB_1RC1LF_0RA0LG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4276_05 : ~halts (TM_from_str "1RB0LG_0LC0RA_1RD1LB_0RE0RD_1LF1RC_0LA---_0LD1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4276_06 : ~halts (TM_from_str "1RB0LG_0LC0RA_1RE1LD_1LB0LF_0RD0LG_0RC---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LA_1LE1RD_1RB0RF_0LD0RG_0LC---_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4276_07 : ~halts (TM_from_str "1RB0LG_0LC0RA_1RE1LD_1LB0LF_0RD1LG_0RC---_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LA_1LE1RD_1RB0RF_0LD1RG_0LC---_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4276_08 : ~halts (TM_from_str "1RB0LG_0LC0RA_1RE1LD_1LB0RF_0RD---_0LC1LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LA_1LE1RD_1RB0LF_0LD---_0RC1RE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4276_09 : ~halts (TM_from_str "1RB0LG_0LC0RA_1RE1LD_1LB1LF_0RD0LG_1RA---_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LA_1LE1RD_1RB1RF_0LD0RG_1LA---_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4276_10 : ~halts (TM_from_str "1RB0LG_0LC0RB_0RA0RD_0LE---_1RF0LG_1LA0LD_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LB_0LA0LD_0RE---_1LF0RG_1RA0RD_1RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4276_11 : ~halts (TM_from_str "1RB0LG_0LC0RB_0RA1RD_1LE1LF_0RD0LF_1LA---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LB_0LA1LD_1RE1RF_0LD0RF_1RA---_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4276_12 : ~halts (TM_from_str "1RB0LG_0LC0RB_0RA1RD_1LE1LF_0RD0LF_1LA---_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LB_0LA1LD_1RE1RF_0LD0RF_1RA---_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4276_13 : ~halts (TM_from_str "1RB0LG_0LC0RB_0RA1RD_1LE1LF_0RD0LF_1LA---_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LB_0LA1LD_1RE1RF_0LD0RF_1RA---_0RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4276_14 : ~halts (TM_from_str "1RB0LG_0LC0RB_0RA1RD_1LE1LF_0RD0LF_1LA---_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LB_0LA1LD_1RE1RF_0LD0RF_1RA---_0RE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
