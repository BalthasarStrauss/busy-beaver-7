(* SBC7_5962.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5962) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5962_00 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LE0LD_0LC---_1RB0RF_1RG1LG_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1RE0RD_0RC---_1LB0LF_1LG1RG_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_5962_01 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LE0LD_0LC---_1RB1RF_1RG1LG_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1RE0RD_0RC---_1LB1LF_1LG1RG_0RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5962_02 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LE0LD_0LC---_1RB1RF_1RG1LG_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1RE0RD_0RC---_1LB1LF_1LG1RG_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5962_03 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LE0LD_0LC0RD_0LF0LG_0RA1RG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1RE0RD_0RC0LD_0RF0RG_0LA1LG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5962_04 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LE0LD_0LC1LG_1RB0RD_0RA1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1RE0RD_0RC1RG_1LB0LD_0LA1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_5962_05 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LE0LD_1LC1LC_1RF1RG_0RA1RA_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [1;0;1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_5962_06 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LE0LD_1LC1LC_1RF1RG_0RA1RA_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [1;0;1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_5962_07 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LE0LD_1LE---_1RB0LF_1LC1RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1RE0RD_1RE---_1LB0RF_1RC1LG_0RA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_5962_08 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LE0LD_1RD1LC_1RF1RG_0RA1RA_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [1;0;1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5962_09 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LF1RD_0RA1RE_0RC0LF_0LG---_1RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=101110 d1a=101 *)
Lemma sbc7_5962_10 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LG0LD_1LE0LB_1RA1LA_0RE0LB_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=101110 d1a=101 *)
Lemma sbc7_5962_11 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LG0LD_1LE0LB_1RA1LA_0RE0LB_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_5962_12 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LG0LD_1LE0LB_1RA1LA_0RE0LB_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_5962_13 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_0LB1LG_0RA---_1RC1RC_0RG0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_5962_14 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_1LB0LG_---0RA_0LA0RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.
