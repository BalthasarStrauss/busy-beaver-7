(* SBC7_971.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 971) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_971_00 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0RA_1RE1RE_1LF0LC_0LG0LE_1LA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;1;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_971_01 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0RA_1RE1RE_1LF0LC_1LG0LE_0RE1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;1;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_971_02 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0RA_1RE1RE_1LF0LC_1LG0LE_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;1;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_971_03 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0RA_1RE1RE_1LF0LC_1LG0LE_1LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;1;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_971_04 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0RA_1RE1RE_1LF0LC_1LG0LE_1LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;1;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_971_05 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0RA_1RE1RE_1LF0LC_1LG0LE_1RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_971_06 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0RA_1RE1RE_1LF0LC_1LG0LE_1RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_971_07 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0RA_1RG0LE_1LF0LG_0RG1LD_1LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;1;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_971_08 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0RA_1RG0LE_1LF0LG_0RG1RB_1LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;1;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_971_09 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0RA_1RG0LE_1LF0LG_1LA1RB_1LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;1;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_971_10 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0RD_0LB0RE_1RF0LF_0LG0RA_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_971_11 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0RD_0RE1LD_1RF0LF_0LG0RA_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_971_12 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0RD_0RF0LE_1LF1RE_1RG0LG_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_971_13 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0RD_0RG0LE_0LF0RA_1LG1LD_1RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_971_14 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0RD_0RG0LE_0LF0RA_1LG1RF_1RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
