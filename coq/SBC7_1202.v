(* SBC7_1202.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1202) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1100 d1a=- *)
Lemma sbc7_1202_00 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LF0LD_1LA1LD_1RA1RG_0LD0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1RF0RD_1RA1RD_1LA1LG_0RD0RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_1202_01 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LF1LD_1RE---_0RA0RB_1LG1LB_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1RF1RD_1LE---_0LA0LB_1RG1RB_1RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_1202_02 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LF1LD_1RE---_0RA0RB_1LG1LB_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1RF1RD_1LE---_0LA0LB_1RG1RB_1RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_1202_03 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LF1LD_1RE---_0RA0RB_1LG1LB_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1RF1RD_1LE---_0LA0LB_1RG1RB_1RA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_1202_04 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LF1LD_1RE---_0RA0RB_1LG1LB_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1RF1RD_1LE---_0LA0LB_1RG1RB_1RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_1202_05 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LF1LD_1RE---_0RA0RB_1LG1LB_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1RF1RD_1LE---_0LA0LB_1RG1RB_1RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1202_06 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RD1RC_0LE---_1RF1LA_0RG0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1202_07 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RD1RC_0LE---_1RF1LA_1LF0RG_0RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1202_08 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RE1LD_0LC0RG_0RF---_1LB1RG_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1202_09 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RE1LD_0LC0RG_0RF---_1LD1RG_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_1202_10 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RE1LD_1LA---_0LG1RF_1LC0RA_0RG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1LE1RD_1RA---_0RG1LF_1RC0LA_0LG1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1202_11 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RE1LD_1LB1RE_0RD0LF_1LG0RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1LE1RD_1RB1LE_0LD0RF_1RG0LC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1202_12 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RF0LD_1LA---_0RF1RC_1LG1LA_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1LF0RD_1RA---_0LF1LC_1RG1RA_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1202_13 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RF1RD_1LB1RC_0RF0LD_0RD1LG_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1202_14 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RF1RD_1LB1RC_0RF0LD_0RD1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
