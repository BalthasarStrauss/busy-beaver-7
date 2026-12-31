(* SBC7_10112.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10112) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_10112_00 : ~halts (TM_from_str "1RB1LF_1RC1RD_0LB1RG_1LB1RE_1LF0RB_0LD0LA_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_10112_01 : ~halts (TM_from_str "1RB1LF_1RC1RD_0RD0RG_1LE0RB_0LA0LD_---0RB_1RG0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011 d1=010 d1a=- *)
Lemma sbc7_10112_02 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LB---_0RG0RE_1RF1RB_1LG0RB_1LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10112_03 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LB0RB_1RG1RE_0LA0LA_1LE1RF_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=01 *)
Lemma sbc7_10112_04 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LB0RB_1RG1RE_1LD0LA_1LE1RF_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_10112_05 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LB1LE_1RF0LC_---1LD_1RA1RG_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_10112_06 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LB1LE_1RF0LC_---1LD_1RA1RG_0RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_10112_07 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LB1RA_1RG1RE_1LC---_0LD0LA_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_10112_08 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LB1RA_1RG1RE_1LC---_0LD0LA_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_10112_09 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LB1RA_1RG1RE_1LC---_0LD0LA_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_10112_10 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LB1RA_1RG1RE_1LF---_0LD0LA_0LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_10112_11 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LB1RA_1RG1RE_1LF---_0LD0LA_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_10112_12 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LB1RA_1RG1RE_1LF---_0LD0LA_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_10112_13 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LB1RG_1LB1RE_1LF0RB_0LD0LA_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=010111 d1a=- *)
Lemma sbc7_10112_14 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LC0RB_1LE0RA_0LA0LE_0RG0LG_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
