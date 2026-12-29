(* SBC7_6052.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6052) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_6052_00 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RA_0LG1LC_1LF0RF_1RC---_1LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_6052_01 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RA_0LG1LC_1LF0RF_1RC---_1LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_6052_02 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RA_0LG1LC_1LF0RF_1RC---_1LF0RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=1101 *)
Lemma sbc7_6052_03 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RD_1RA1RD_1LF0LE_1LB0LG_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001011 d1=011011 d1a=01101 *)
Lemma sbc7_6052_04 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RE_0LE1LC_1LF1RF_1RG---_0LG0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6052_05 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RE_1LB0LD_1RF1RF_1RA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_6052_06 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RE_1LE1LC_0LG1RF_1RF0RA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_6052_07 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RE_1LE1LC_1LF1RF_1RG0RA_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_6052_08 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RE_1LE1LC_1LG1RF_1RF0RA_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6052_09 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RF_1LE1LE_1LB1RG_1RD0RF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6052_10 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RG_1RE1LD_0LF1RA_0LE0LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6052_11 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RG_1RE1LD_0LF1RA_1RB0LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=001110 d1a=- *)
Lemma sbc7_6052_12 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB1LA_1RD1LE_1LC0RF_1RG1LF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E E A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;0;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=001110 d1a=- *)
Lemma sbc7_6052_13 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB1LA_1RF1LE_1LC0RF_1RG1LF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E E A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;0;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_6052_14 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB1RF_---0LE_1LB1RC_1RG0RF_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.
