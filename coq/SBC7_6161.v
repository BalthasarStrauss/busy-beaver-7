(* SBC7_6161.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6161) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_6161_00 : ~halts (TM_from_str "1RB0RF_0LC1RG_1LA1LD_1LE0LC_1RA0LD_1LG1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LG_1RA1RD_1RE0RC_1LA0RD_1RG1LG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_6161_01 : ~halts (TM_from_str "1RB0RF_0LC1RG_1LD1LC_1RE0LA_0RG0RA_1RE1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LG_1RD1RC_1LE0RA_0LG0LA_1LE1RB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_6161_02 : ~halts (TM_from_str "1RB0RF_0LC1RG_1LD1LC_1RE0LA_1RB0RA_1RE1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LG_1RD1RC_1LE0RA_1LB0LA_1LE1RB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6161_03 : ~halts (TM_from_str "1RB0RF_0LC1RG_1LD1RC_1RA1RE_---1LF_0RA0LB_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6161_04 : ~halts (TM_from_str "1RB0RF_0LC1RG_1LD1RC_1RE0LB_0RA1RF_0LG---_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_6161_05 : ~halts (TM_from_str "1RB0RF_0LC1RG_1LE0RD_1LB1RA_1RA0LB_1RG---_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LG_1RE0LD_1RB1LA_1LA0RB_1LG---_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_6161_06 : ~halts (TM_from_str "1RB0RF_0LC1RG_1LE0RD_1LB1RA_1RA0LB_1RG---_1LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LG_1RE0LD_1RB1LA_1LA0RB_1LG---_1RG0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6161_07 : ~halts (TM_from_str "1RB0RF_0LC1RG_1LE1RD_1LE---_1RA0LB_0RA0LB_0RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6161_08 : ~halts (TM_from_str "1RB0RF_0LC1RG_1LE1RD_1LE---_1RA0LB_0RA0LB_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6161_09 : ~halts (TM_from_str "1RB0RF_0LC1RG_1LE1RD_1LE---_1RA0LB_0RA0LC_0RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6161_10 : ~halts (TM_from_str "1RB0RF_0LC1RG_1LE1RD_1LE---_1RA0LB_0RA0LC_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6161_11 : ~halts (TM_from_str "1RB0RF_0LC1RG_1LE1RD_1LE---_1RA0LB_0RA0LD_0RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6161_12 : ~halts (TM_from_str "1RB0RF_0LC1RG_1LE1RD_1LE---_1RA0LB_0RA0LD_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6161_13 : ~halts (TM_from_str "1RB0RF_0LC1RG_1LE1RD_1LE---_1RA0LB_0RA0LD_0RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6161_14 : ~halts (TM_from_str "1RB0RF_0LC1RG_1LE1RD_1LE---_1RF0LB_0RA0LB_0RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.
