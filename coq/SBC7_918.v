(* SBC7_918.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 918) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_918_00 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RF_1LE0LB_1RE1RF_0RA0RG_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_918_01 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RF_1LE0LB_1RF1RC_0RA1RG_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_918_02 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RF_1RE0LD_0LF1RF_0RA0LG_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_918_03 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RF_1RE0LD_0LF1RF_0RA0LG_1LD1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_918_04 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RF_1RE0LD_0LF1RF_0RA1LG_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_918_05 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RG_0LE0LB_1RF0RE_1RG0LD_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_918_06 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RG_0LE0LD_1LF1RC_1RF1RG_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_918_07 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RG_0LE0LE_1RA1LF_0RB1RF_0RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_918_08 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RG_0LE0LE_1RA1LF_0RB1RF_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_918_09 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RG_0LE0LE_1RA1LF_0RB1RF_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_918_10 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RG_0LE0LE_1RA1LF_0RB1RF_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_918_11 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RG_0LE0LE_1RA1LF_0RB1RF_0RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_918_12 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RG_0LE0LE_1RA1LF_0RB1RF_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_918_13 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RG_0LE0LE_1RA1LF_0RG1RF_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_918_14 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RG_0RD0LE_1LF0LC_1RF1RG_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.
