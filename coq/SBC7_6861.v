(* SBC7_6861.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6861) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6861_00 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD1LE_1RA0LC_0RB0LA_0LE0RA_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101 d1=111 d1a=11 *)
Lemma sbc7_6861_01 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD1RC_0RA1LE_0LG1LB_---1LE_1RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RF_1RD1LC_0LA1RE_0RG1RB_---1RE_1LD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1] [1;1;1] [1;1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6861_02 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD1RC_1RE0LC_---0RF_1RA1LA_0RE1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6861_03 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD1RC_1RE0LC_---0RF_1RA1RA_0RE1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6861_04 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD0LD_0RE0LD_1LF1RA_0LC1LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6861_05 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD0LD_0RE1RF_1LF1RA_0LC1LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6861_06 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD0LE_1LC0RF_1LC0LE_1RA0LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6861_07 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD0LE_1LC0RF_1LC0LE_1RA0LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_6861_08 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD0LE_1LC0RF_1LC0LE_1RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6861_09 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD0LE_1LC0RF_1LC0LE_1RA1RA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6861_10 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD0LE_1LC0RF_1LC0LF_1RA0LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_6861_11 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD0LE_1LE0RF_1LC0LE_1RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=111010 d1a=111 *)
Lemma sbc7_6861_12 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD0LF_1LE0RA_---0LD_0LA1LG_1LC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_6861_13 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD0RA_0RE0RE_1LF1RB_0LB1LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6861_14 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD1LC_0LE1RA_0RD1LB_---1LE_0LB1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
