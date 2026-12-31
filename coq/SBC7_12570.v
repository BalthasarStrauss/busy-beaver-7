(* SBC7_12570.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12570) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12570_00 : ~halts (TM_from_str "1RB1RG_1RC1RD_0RD---_1LE1LF_0LB0RF_0RA0LD_0RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12570_01 : ~halts (TM_from_str "1RB1RG_1RC1RD_0RD---_1LE1LF_0LB0RF_0RA0LD_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_12570_02 : ~halts (TM_from_str "1RB1RG_1RC1RD_0RD0LD_1LE1RF_0LB0RC_0RA0LB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_12570_03 : ~halts (TM_from_str "1RB1RG_1RC1RD_0RD0LD_1LE1RF_0LB0RC_0RA1LE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_12570_04 : ~halts (TM_from_str "1RB1RG_1RC1RD_0RD0LD_1LE1RF_0LB0RC_0RA1RC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_12570_05 : ~halts (TM_from_str "1RB1RG_1RC1RD_0RD0LD_1LE1RF_0LB0RC_0RA1RD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_12570_06 : ~halts (TM_from_str "1RB1RG_1RC1RD_0RD0LD_1LE1RF_0LB0RC_0RA1RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_12570_07 : ~halts (TM_from_str "1RB1RG_1RC1RD_0RD0RA_0LE0RC_1LF---_0LA1LG_1LF0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_12570_08 : ~halts (TM_from_str "1RB1RG_1RC1RD_0RD0RA_1LE0RC_1LF1RE_0LA0LE_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_12570_09 : ~halts (TM_from_str "1RB1RG_1RC1RD_0RD0RA_1LE0RC_1LF1RE_0LA0LE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12570_10 : ~halts (TM_from_str "1RB1RG_1RC1RD_0RD1LF_0LE0RA_1RD0LF_1LE1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12570_11 : ~halts (TM_from_str "1RB1RG_1RC1RD_0RD1RE_0LE0RA_1LF0RC_1RD0LC_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12570_12 : ~halts (TM_from_str "1RB1RG_1RC1RD_0RD1RE_0LE0RA_1LF0RC_1RD0LC_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12570_13 : ~halts (TM_from_str "1RB1RG_1RC1RD_0RD1RE_0LE0RA_1LF0RC_1RD0LC_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12570_14 : ~halts (TM_from_str "1RB1RG_1RC1RD_0RD1RG_0LE0RA_1LF0RC_1RD0LC_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
