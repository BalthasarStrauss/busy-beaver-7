(* SBC7_9410.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9410) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=111 d1=100 d1a=- *)
Lemma sbc7_9410_00 : ~halts (TM_from_str "1RB1LE_0RC1RC_1RD1RG_1LA0RF_1LD0LD_0RC0LD_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;1] [1;0;0] [1;1;1] (@nil Sym) [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9410_01 : ~halts (TM_from_str "1RB1LE_0RC1RD_0RD0RB_1LE1RA_0LF1RG_0LA0LB_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9410_02 : ~halts (TM_from_str "1RB1LE_0RC1RD_0RD1LD_1LA1RB_0LF0LA_0LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_0LD1RD_1RA1LB_0RF0RA_0RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_9410_03 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA0LA_1RC0RF_0LB0LA_0RE1RG_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_9410_04 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA0RE_0RE0RF_0LC1RD_0LA0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E E C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_9410_05 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA0RE_0RE1RF_0LC1RD_0RC0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E E C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9410_06 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD---_1RE0RG_0RB0LF_1RA1LF_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9410_07 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD---_1RE0RG_0RB0LF_1RA1LF_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9410_08 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0LF_0LA1RC_1LD0RC_0RA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0RF_0RA1LC_1RD0LC_0LA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9410_09 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0LF_0LA1RG_1LD0RC_0RA0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0RF_0RA1LG_1RD0LC_0LA0RD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9410_10 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0LF_0LA1RG_1LD0RG_0RA0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0RF_0RA1LG_1RD0LG_0LA0RD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9410_11 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0LG_0LA---_0LF0RC_0RC0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0RG_0RA---_0RF0LC_0LC0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9410_12 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0LG_0LA---_0LF0RG_0RC0LD_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0RG_0RA---_0RF0LG_0LC0RD_0LA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9410_13 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0LG_0LA---_0LF0RG_0RC0LD_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0RG_0RA---_0RF0LG_0LC0RD_0LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9410_14 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0LG_0LA---_0LF0RG_0RC0LD_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0RG_0RA---_0RF0LG_0LC0RD_0LA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
