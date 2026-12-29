(* SBC7_5445.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5445) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5445_00 : ~halts (TM_from_str "1RB0RC_1RC1LB_0RD1LE_0LE1RF_1RD0LB_0RA0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5445_01 : ~halts (TM_from_str "1RB0RC_1RC1LB_0RD1LE_0LE1RF_1RD0LB_0RA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5445_02 : ~halts (TM_from_str "1RB0RC_1RC1LB_0RD1LE_0LE1RF_1RD0LB_0RA0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5445_03 : ~halts (TM_from_str "1RB0RC_1RC1LB_0RD1LE_0LE1RF_1RD0LB_0RA1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5445_04 : ~halts (TM_from_str "1RB0RC_1RC1LB_0RD1LE_0LE1RF_1RD0LB_0RA1RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5445_05 : ~halts (TM_from_str "1RB0RC_1RC1LB_1RD1RA_1RE---_0LF0LF_1LB0LG_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5445_06 : ~halts (TM_from_str "1RB0RC_1RC1LB_1RD1RA_1RE---_0LF0LF_1LB0LG_0RG1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5445_07 : ~halts (TM_from_str "1RB0RC_1RC1LB_1RD1RA_1RE---_0LF0LF_1LE1LG_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5445_08 : ~halts (TM_from_str "1RB0RC_1RC1LB_1RD1RA_1RE---_0LF0LF_1LE1LG_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5445_09 : ~halts (TM_from_str "1RB0RC_1RC1LB_1RD1RA_1RE---_0LF0LF_1RA0LG_1RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_5445_10 : ~halts (TM_from_str "1RB0RC_1RC1LC_0LD1RE_1LB0RC_0RC1RF_0RA0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_5445_11 : ~halts (TM_from_str "1RB0RC_1RC1LC_0LD1RE_1LB1LB_0RC1RF_0RA0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_5445_12 : ~halts (TM_from_str "1RB0RC_1RC1LC_0LD1RE_1RC1LB_0RC1RF_0RA0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_5445_13 : ~halts (TM_from_str "1RB0RC_1RC1LC_0LD1RE_1RC1LB_0RC1RF_0RA0RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5445_14 : ~halts (TM_from_str "1RB0RC_1RC1LC_0RD0LE_1LE1RG_0LF---_1RC0LC_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
