(* SBC7_7259.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7259) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7259_00 : ~halts (TM_from_str "1RB1LB_0LC1RE_1LA0RD_0LC1RE_0RD1RF_0RC0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7259_01 : ~halts (TM_from_str "1RB1LB_0LC1RE_1LA0RD_0LC1RE_0RD1RF_0RC0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7259_02 : ~halts (TM_from_str "1RB1LB_0LC1RE_1LA0RD_0LE1LE_0RB1RF_0RC0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_7259_03 : ~halts (TM_from_str "1RB1LB_0LC1RE_1LA0RD_0LE1RE_0RB1RF_0RC0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_7259_04 : ~halts (TM_from_str "1RB1LB_0LC1RE_1LD0LD_0RB1LE_0RF0LF_1RD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1LE_1RD0RD_0LB1RE_0LF0RF_1LD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7259_05 : ~halts (TM_from_str "1RB1LB_0LC1RE_1RD0RB_0LD1LA_0RB1RF_0RC0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7259_06 : ~halts (TM_from_str "1RB1LB_0LC1RE_1RD0RB_0LD1LA_0RB1RF_0RC0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7259_07 : ~halts (TM_from_str "1RB1LB_0LC1RE_1RF1RD_1LB1RE_0RG0LA_0RD---_0LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7259_08 : ~halts (TM_from_str "1RB1LB_0LC1RF_---0LD_1LE1LE_1LA0LB_1LC0RG_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1LF_---0RD_1RE1RE_1RA0RB_1RC0LG_1LF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7259_09 : ~halts (TM_from_str "1RB1LB_0LC1RF_0LG0RD_1RE0RF_1LB0RA_---1LE_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1LF_0RG0LD_1LE0LF_1RB0LA_---1RE_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7259_10 : ~halts (TM_from_str "1RB1LB_0LC1RF_0LG0RD_1RE1LB_1LB0RA_---1LC_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1LF_0RG0LD_1LE1RB_1RB0LA_---1RC_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7259_11 : ~halts (TM_from_str "1RB1LB_0LC1RF_0LG0RD_1RE1LB_1LB0RA_---1LE_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1LF_0RG0LD_1LE1RB_1RB0LA_---1RE_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7259_12 : ~halts (TM_from_str "1RB1LB_0LC1RF_0LG0RD_1RE1LB_1LB0RA_---1LG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC1LF_0RG0LD_1LE1RB_1RB0LA_---1RG_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_7259_13 : ~halts (TM_from_str "1RB1LB_0LC1RF_1RA1LD_0LE0RB_1LB1RG_0RD0RE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7259_14 : ~halts (TM_from_str "1RB1LB_0LC1RF_1RD0LD_0LE0RF_1LA1RE_0RG0RA_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.
