(* SBC7_12178.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12178) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12178_00 : ~halts (TM_from_str "1RB1RF_1RC1LD_1RD0LF_1RE0RD_1LC0RA_1LC1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12178_01 : ~halts (TM_from_str "1RB1RF_1RC1LD_1RD0LG_0RE0RD_1LF1RA_0LC---_0RE0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12178_02 : ~halts (TM_from_str "1RB1RF_1RC1LD_1RD0LG_0RE0RD_1LF1RA_0LC---_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12178_03 : ~halts (TM_from_str "1RB1RF_1RC1LD_1RD0RA_1LB1RE_0RG0RF_---0LD_1LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12178_04 : ~halts (TM_from_str "1RB1RF_1RC1LD_1RD0RB_0LE1RA_1LA1LC_0RD0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12178_05 : ~halts (TM_from_str "1RB1RF_1RC1LD_1RD0RB_0LE1RA_1LA1LC_0RD1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12178_06 : ~halts (TM_from_str "1RB1RF_1RC1LD_1RD1LF_0RE0RD_1LF1RA_0LC0RG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12178_07 : ~halts (TM_from_str "1RB1RF_1RC1LD_1RD1LF_0RE0RD_1LF1RA_0LC1RG_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12178_08 : ~halts (TM_from_str "1RB1RF_1RC1LD_1RD1LF_0RE0RD_1LF1RA_0LC1RG_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_12178_09 : ~halts (TM_from_str "1RB1RF_1RC1LE_0LD---_0LF0LE_0RA1RD_1RG1LD_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12178_10 : ~halts (TM_from_str "1RB1RF_1RC1LE_0LD---_0LF0LE_0RA1RD_1RG1LD_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12178_11 : ~halts (TM_from_str "1RB1RF_1RC1LE_0LD0RA_1LB0RC_1LB1RG_---0LE_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12178_12 : ~halts (TM_from_str "1RB1RF_1RC1LE_0LD0RA_1LB0RC_1LB1RG_---0RD_0RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12178_13 : ~halts (TM_from_str "1RB1RF_1RC1LE_0LD0RG_1RG1LE_0LD1LF_0RC---_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12178_14 : ~halts (TM_from_str "1RB1RF_1RC1LE_0LD1LA_1RA1LC_0LB0RA_0RE0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
