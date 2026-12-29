(* SBC7_4892.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4892) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4892_00 : ~halts (TM_from_str "1RB0RA_1RC0RG_0RD1LF_1RE---_1LF0LC_1RA0LE_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4892_01 : ~halts (TM_from_str "1RB0RA_1RC0RG_0RD1LG_0LE---_1LF1RE_1RA0LE_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4892_02 : ~halts (TM_from_str "1RB0RA_1RC0RG_0RD1LG_0LE---_1LF1RE_1RA1RC_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4892_03 : ~halts (TM_from_str "1RB0RA_1RC0RG_0RD1LG_1RE---_1LF0LC_1RA0LE_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4892_04 : ~halts (TM_from_str "1RB0RA_1RC0RG_0RD1LG_1RE---_1LF1RE_1RA1RC_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_4892_05 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LC1LD_0LA0LE_0LB1LF_0RA---_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LG_1RC1RD_0RA0RE_0RB1RF_0LA---_1RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_4892_06 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LC1LD_0LA0LE_0LB1LF_0RA---_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LG_1RC1RD_0RA0RE_0RB1RF_0LA---_1RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4892_07 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD---_1LE1LD_1RF0LF_0LD1LG_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LG_1RD---_1RE1RD_1LF0RF_0RD1RG_0LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4892_08 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD0LD_1LF0RE_0RF1LD_1RA0LC_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4892_09 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD0LD_1LF0RE_0RF1LD_1RA0LC_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_4892_10 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD0LE_0LE0RD_1LF0LE_1LG---_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LG_1RD0RE_0RE0LD_1RF0RE_1RG---_1LA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B E G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4892_11 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD0LE_1RA0LE_0RF1RC_0LC---_0RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_4892_12 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD0LE_1RA1RE_0RA1LF_0RC0LC_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;1;0;1] [0;1;1;1;0;1] [0;1;0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_4892_13 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD0LG_0LF1LE_1RA0LC_1RE1RF_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4892_14 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD0RA_1RF0LE_1LC1RC_1RB1RA_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E D A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.
