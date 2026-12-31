(* SBC7_12032.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12032) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_12032_00 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LE0LD_0RE0LB_1RA0RG_0LD0RE_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_12032_01 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LE0LD_0RE0LB_1RA0RG_0LD0RF_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110110 d1a=11011 *)
Lemma sbc7_12032_02 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LE0LD_0RE0LB_1RA1LA_1RG0RE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_12032_03 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LE0LD_0RE0LB_1RA1RB_0LD0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_12032_04 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LE0LD_0RE0LB_1RA1RB_0LD0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110110 d1a=11011 *)
Lemma sbc7_12032_05 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LE0LD_0RE0LB_1RA1RB_1RG0RE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110110 d1a=11011 *)
Lemma sbc7_12032_06 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LE0LD_0RE0LB_1RA1RB_1RG0RF_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_12032_07 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LE0LD_0RE0LB_1RA1RG_0LD0RE_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_12032_08 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LE0LD_0RE0LB_1RA1RG_0LD0RF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_12032_09 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LE0LD_0RE0LB_1RA1RG_0LD0RF_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12032_10 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LE0LD_1LB0RA_1RD0LG_0LC0RB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12032_11 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LE0LD_1LB0RA_1RD0LG_1LC0RB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12032_12 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LE0LD_1LB0RA_1RD1LG_0LC0RB_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12032_13 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LE0LD_1LB0RA_1RD1LG_1LC0RB_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=000 d1a=0001 *)
Lemma sbc7_12032_14 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LE1LA_---1RC_1LB0RF_0RG0LE_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1] [0;0;0] [1;1;1] [0;0;0;1] [1] 15000%N. Qed.
