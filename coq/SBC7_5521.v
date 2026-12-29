(* SBC7_5521.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5521) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5521_00 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LB_0RE1LG_1LB1RC_0LB1LA_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5521_01 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LB_0RE1LG_1LB1RC_0LD0LF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5521_02 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LB_0RE1LG_1LB1RC_1RB0LF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5521_03 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LB_0RE1LG_1LF1RC_0LC0LA_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5521_04 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LB_0RE1LG_1LF1RC_0RC0LA_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5521_05 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LB_0RE1LG_1LF1RC_0RC0LE_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5521_06 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LC_1LE1RA_0LC0LB_0RB0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5521_07 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LC_1LE1RA_0LC0LB_0RB0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5521_08 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LC_1LE1RA_0LC0LB_0RB1RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5521_09 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LC_1LE1RA_0LC0LE_0RB0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5521_10 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LC_1LE1RA_0LC0LE_0RB0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5521_11 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LC_1LE1RA_0LC0LE_0RB1RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5521_12 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LC_1LE1RA_0LC0LG_0RB0RE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5521_13 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LC_1LE1RA_0LC0LG_0RB0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5521_14 : ~halts (TM_from_str "1RB0RD_0LC0RF_1RD1LC_1LE1RA_0LD0LB_0RB0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
