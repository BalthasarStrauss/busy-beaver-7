(* SBC7_11979.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11979) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_11979_00 : ~halts (TM_from_str "1RB1RF_0RC1RF_0LD0RA_1LE---_0LG1RF_0RC0RD_0RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11979_01 : ~halts (TM_from_str "1RB1RF_0RC1RF_1RD0LE_0LC1RA_1LA1LC_0RD1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_11979_02 : ~halts (TM_from_str "1RB1RF_0RC1RF_1RD1RE_0LE0RG_1LC1LF_0RC0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11979_03 : ~halts (TM_from_str "1RB1RF_0RC1RG_0LD0RE_1RE1LC_0RF0LF_1LC1RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11979_04 : ~halts (TM_from_str "1RB1RF_0RC1RG_0RD---_1LE0RA_0LF0LG_1RD0RE_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=010011 d1a=01 *)
Lemma sbc7_11979_05 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LB0LD_0LE---_0RF1LC_1LG0RA_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101111 d1=101101 d1a=1 *)
Lemma sbc7_11979_06 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LB0LD_0LE0RA_1LF1LC_1RA---_0RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110011 d1=111011 d1a=111 *)
Lemma sbc7_11979_07 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LD0RA_0LE1RF_1RA0LF_1LD0RC_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0;1;1] [1;1;1;0;1;1] [0;1;0;1;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11979_08 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LD1RF_0LE0RB_1RB0LB_0RD0LE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11979_09 : ~halts (TM_from_str "1RB1RF_0RC1RG_1RD---_1LE0RG_1LA1LF_0RD0LE_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11979_10 : ~halts (TM_from_str "1RB1RF_0RC1RG_1RD---_1LE0RG_1LA1LF_0RD0LE_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111 d1=101 d1a=- *)
Lemma sbc7_11979_11 : ~halts (TM_from_str "1RB1RF_0RC1RG_1RD0LE_1LC0RG_1LA0LD_1RG0LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [1;0;1] [0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11979_12 : ~halts (TM_from_str "1RB1RF_1LB0LC_0LD1LC_1RE1LC_1RA1RA_0RE0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11979_13 : ~halts (TM_from_str "1RB1RF_1LB0LC_0LD1LC_1RE1RA_1RA---_0LD0RG_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11979_14 : ~halts (TM_from_str "1RB1RF_1LB0LC_0LD1LC_1RE1RA_1RA---_1RB0RG_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
