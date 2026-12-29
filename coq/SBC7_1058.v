(* SBC7_1058.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1058) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1058_00 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RF_1RB1LE_0RF1RF_0RA0LG_1LD1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_1058_01 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RG_0LF0LE_0LA1LD_1RA1RB_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_1058_02 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RG_0RB1LE_0LF0LE_1LB0RD_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1058_03 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RG_1RB0LE_0LF1RE_0RC1LC_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1058_04 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RG_1RB0LE_0RF0LF_0LC1LD_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1058_05 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RG_1RB0LE_0RF0LF_0LC1LD_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1058_06 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RG_1RB0LE_0RF0LF_0LC1LD_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_1058_07 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RG_1RB0LE_0RG0LF_1LE0RA_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_1058_08 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RG_1RB0LE_0RG0LF_1LE0RD_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1058_09 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RG_1RB0LE_1LA0LF_0LC0RF_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1058_10 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RG_1RB0LE_1LA0LF_0LC0RF_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1058_11 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RG_1RB0LE_1LA0LF_0LC0RF_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1058_12 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RG_1RB0LE_1LA0LF_0LC1LD_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1058_13 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RG_1RB0LE_1LA0LF_0LC1LD_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1058_14 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RG_1RB0LE_1LA0LF_0LC1LD_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.
