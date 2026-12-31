(* SBC7_11266.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11266) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11266_00 : ~halts (TM_from_str "1RB1RD_0RC0LD_1RD1RF_1LE1RG_0LA0RB_0RE1LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11266_01 : ~halts (TM_from_str "1RB1RD_0RC0LD_1RD1RF_1LE1RG_0LA0RB_0RE1LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11266_02 : ~halts (TM_from_str "1RB1RD_0RC0LD_1RD1RF_1LE1RG_0LA0RB_0RE1LF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11266_03 : ~halts (TM_from_str "1RB1RD_0RC0LD_1RD1RF_1LE1RG_0LA0RB_0RE1RA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11266_04 : ~halts (TM_from_str "1RB1RD_0RC0LD_1RD1RF_1LE1RG_0LA0RB_0RE1RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11266_05 : ~halts (TM_from_str "1RB1RD_0RC0LD_1RD1RF_1LE1RG_0LA0RB_0RE1RC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11266_06 : ~halts (TM_from_str "1RB1RD_0RC0LD_1RD1RF_1LE1RG_0LA0RB_0RE1RD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11266_07 : ~halts (TM_from_str "1RB1RD_0RC0LD_1RD1RF_1LE1RG_0LA0RB_0RE1RE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11266_08 : ~halts (TM_from_str "1RB1RD_0RC0LD_1RD1RF_1LE1RG_0LA0RB_0RE1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_11266_09 : ~halts (TM_from_str "1RB1RD_0RC0LD_1RD1RG_1LE0RB_1LA0LF_1LE0LA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11266_10 : ~halts (TM_from_str "1RB1RD_0RC0LE_1LC0LD_0RA0RG_1RF1LE_1RA1LB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11266_11 : ~halts (TM_from_str "1RB1RD_0RC0LE_1LD---_0LB0RA_1RF1LE_0RF0LG_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 1%nat G A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_11266_12 : ~halts (TM_from_str "1RB1RD_0RC0LE_1LD0RA_0LB0RB_1LF1RA_0LG---_1LB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11266_13 : ~halts (TM_from_str "1RB1RD_0RC0LE_1LD0RF_0LE1LG_1RF1LD_0RG---_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11266_14 : ~halts (TM_from_str "1RB1RD_0RC0LE_1LD1RA_1LE0RF_0RG0RF_0RB0LC_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
