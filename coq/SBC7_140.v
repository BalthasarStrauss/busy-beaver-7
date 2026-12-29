(* SBC7_140.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 140) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_140_00 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LA1RC_1RE0RA_1RF1RF_1LB1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_140_01 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LA1RC_1RE0RG_1RF0RG_0LD1RF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_140_02 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LA1RC_1RE1RE_1RF0LD_0LF0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_140_03 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LD1RC_1RE0LB_1RG0RF_0RA---_0LE0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=101110 d1a=1011 *)
Lemma sbc7_140_04 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LG1LA_1RE0RA_0RF0LD_1LC---_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LD_1RG1RA_1LE0LA_0LF0RD_1RC---_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B G A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;0] [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_140_05 : ~halts (TM_from_str "1RB0LB_0LC0RD_1RB1LD_1LE1RF_1LA1LB_0RA1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LD_1LB1RD_1RE1LF_1RA1RB_0LA1LG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_140_06 : ~halts (TM_from_str "1RB0LB_0LC0RD_1RD1LB_0RE0LA_1RF1RF_0RG---_1LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_140_07 : ~halts (TM_from_str "1RB0LB_0LC0RE_0LE1RD_1LA---_1RF1RD_0RG0RG_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_140_08 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE0LD_1LA0LF_1RF---_1LC1RG_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE0RD_1RA0RF_1LF---_1RC1LG_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_140_09 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RF0LD_1LA---_1LC0RE_1LD1RG_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LF0RD_1RA---_1RC0LE_1RD1LG_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_140_10 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RF0LD_1LA---_1LC0RE_1RG1RE_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LF0RD_1RA---_1RC0LE_1LG1LE_0RG1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_140_11 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RF0LD_1LA1RG_1RF0RE_1LC1LD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_0LF0RD_1RA1LG_1LF0LE_1RC1RD_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_140_12 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LA1LD_1LA---_0RG1RF_1LC0RG_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1RA1RD_1RA---_0LG1LF_1RC0LG_1LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_140_13 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LD1LC_1RE1LB_---1LF_0RF1RG_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LE_1RD1RC_1LE1RB_---1RF_0LF1LG_0LA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_140_14 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LD1RC_0LE0LB_1RF---_0RG0RG_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
