(* SBC7_981.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 981) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_981_00 : ~halts (TM_from_str "1RB---_1RC0RE_1RD0RB_1LE0LA_0RD0LF_1LG1RG_1LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_981_01 : ~halts (TM_from_str "1RB---_1RC0RE_1RD0RB_1LE0LA_0RD0LF_1LG1RG_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_981_02 : ~halts (TM_from_str "1RB---_1RC0RE_1RD1LB_1RE0LF_1LD0RG_1LE0LF_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_981_03 : ~halts (TM_from_str "1RB---_1RC0RE_1RD1LB_1RE0LG_1LF0RA_0RC0LD_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_981_04 : ~halts (TM_from_str "1RB---_1RC0RE_1RD1LB_1RE0LG_1LF0RA_0RC0LG_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_981_05 : ~halts (TM_from_str "1RB---_1RC0RE_1RD1LB_1RE0LG_1LF0RA_0RE0LD_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_981_06 : ~halts (TM_from_str "1RB---_1RC0RE_1RD1LB_1RE0LG_1LF0RA_1RC0LG_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_981_07 : ~halts (TM_from_str "1RB---_1RC0RE_1RD1LC_1LB0RF_0RG0LF_1LE1RB_0LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_981_08 : ~halts (TM_from_str "1RB---_1RC0RE_1RD1LE_0LC0RA_0RD0LF_1LG1RF_1RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_981_09 : ~halts (TM_from_str "1RB---_1RC0RE_1RD1LE_0LC0RA_0RD0LF_1LG1RF_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_981_10 : ~halts (TM_from_str "1RB---_1RC0RE_1RD1RG_0LD1LE_0LG0LF_1LE1RF_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_981_11 : ~halts (TM_from_str "1RB---_1RC0RE_1RD1RG_0LE0LF_0LG0LF_1LE1RF_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_981_12 : ~halts (TM_from_str "1RB---_1RC0RE_1RD1RG_1LB0LF_0LG0LF_1LE1RF_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_981_13 : ~halts (TM_from_str "1RB---_1RC0RE_1RD1RG_1LB1LE_0LG0LF_1LE1RF_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_981_14 : ~halts (TM_from_str "1RB---_1RC0RE_1RD1RG_1LB1RD_0LG0LF_1LE1RF_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
