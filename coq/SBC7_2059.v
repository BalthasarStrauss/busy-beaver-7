(* SBC7_2059.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2059) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2059_00 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD0LF_0RE0LG_1RC0LF_0LD0RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RD0RF_0LE0RG_1LC0RF_0RD0LB_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_2059_01 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD0RE_0RC1RF_0LF---_1LB0RG_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [1;0;1;1;0;1] [0;1;0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_2059_02 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD0RF_1RE1RD_0RC1RA_0LG---_1LG0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_2059_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD1LB_0LE1RF_1RC---_1RF0RG_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_2059_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD1LB_0RC0RE_1RF1LE_---0RG_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_2059_05 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD1LB_0RC1RE_1RF0RG_---0RG_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_2059_06 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD1LB_0RC1RE_1RF0RG_---1LC_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [1;0;1;1;0;1] [0;1;0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_2059_07 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD1LB_0RC1RE_1RF0RG_---1LD_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_2059_08 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD1LB_0RE1RF_---0RF_1LG0RG_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_2059_09 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD1LB_0RE1RF_---1LB_1LG0RG_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_2059_10 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD1LB_1LA1RE_1RF0RG_---0RG_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_2059_11 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD1LB_1LA1RE_1RF0RG_---0RG_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_2059_12 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD1LB_1LE1RE_1RF0LB_---0RG_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_2059_13 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD1LB_1LE1RE_1RF0RG_---0RG_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_2059_14 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD1LB_1LE1RF_1RF---_1RF0RG_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.
