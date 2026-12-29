(* SBC7_7299.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7299) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7299_00 : ~halts (TM_from_str "1RB1LB_0RC1RC_1LD0LG_1LE0RG_1LA1LF_1LA---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1LC_1RD0RG_1RE0LG_1RA1RF_1RA---_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_7299_01 : ~halts (TM_from_str "1RB1LB_0RC1RC_1RD0LE_0RE0RA_1LF0RC_0LC0LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_7299_02 : ~halts (TM_from_str "1RB1LB_0RC1RC_1RD0LE_1RE0RA_1LF0RC_---0LG_1LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_7299_03 : ~halts (TM_from_str "1RB1LB_0RC1RD_1LD0RA_1LE0LG_0LF0RF_1RB0LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1LD_1RD0LA_1RE0RG_0RF0LF_1LB0RC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7299_04 : ~halts (TM_from_str "1RB1LB_0RC1RD_1LD1RB_0LE---_1RG1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1LD_1RD1LB_0RE---_1LG1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7299_05 : ~halts (TM_from_str "1RB1LB_0RC1RD_1LD1RE_0LE0RG_1RF0LB_0RC1LA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_7299_06 : ~halts (TM_from_str "1RB1LB_0RC1RD_1RD---_0LE0LB_1RF1LD_0RG0RF_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7299_07 : ~halts (TM_from_str "1RB1LB_0RC1RE_0LD0RE_1RE0LE_0RF0LF_1LC1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7299_08 : ~halts (TM_from_str "1RB1LB_0RC1RE_1LD0RA_1LB1LE_0LD0LF_1RB0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1LE_1RD0LA_1RB1RE_0RD0RF_1LB0RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7299_09 : ~halts (TM_from_str "1RB1LB_0RC1RE_1LD0RA_1LB1LE_0LD0LF_1RB0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1LE_1RD0LA_1RB1RE_0RD0RF_1LB0RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7299_10 : ~halts (TM_from_str "1RB1LB_0RC1RF_1LD0RA_0LE0LG_1RB0LF_1LC1LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC1LF_1RD0LA_0RE0RG_1LB0RF_1RC1RC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_7299_11 : ~halts (TM_from_str "1RB1LB_0RC1RF_1RD---_0RE0RB_1LA0RC_1RE0LG_1LF0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C B (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101111 d1=101101 d1a=1 *)
Lemma sbc7_7299_12 : ~halts (TM_from_str "1RB1LB_0RC1RF_1RD0LE_1LA0RF_1LD0RG_1RE0LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101111 d1=101101 d1a=1 *)
Lemma sbc7_7299_13 : ~halts (TM_from_str "1RB1LB_0RC1RF_1RD0LE_1LA0RF_1LD1RG_1RE0LD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_7299_14 : ~halts (TM_from_str "1RB1LB_0RC1RG_0LD0RE_1LE0LD_1RF1LC_1RA0RF_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.
