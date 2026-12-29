(* SBC7_6150.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6150) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_6150_00 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RF1LD_1RD0LE_0LF0LC_1RA1RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_6150_01 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RF1LD_1RD0LE_0LF0LC_1RA1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_6150_02 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RF1LD_1RD0LE_1LB0LC_1RA1RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_6150_03 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RF1LD_1RD0LE_1LB0LC_1RA1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_6150_04 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RF1LD_1RD0LE_1LD0LC_1RA1RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_6150_05 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RF1LD_1RD0LE_1LD0LC_1RA1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_6150_06 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RF1LD_1RD0LE_1RB0LC_1RA1RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_6150_07 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RF1LD_1RD0LE_1RB0LC_1RA1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6150_08 : ~halts (TM_from_str "1RB0RF_0LC1RD_1LA0RB_1LE0RG_1RC0LE_---1LD_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6150_09 : ~halts (TM_from_str "1RB0RF_0LC1RD_1LA1LC_---1RE_0RA1RF_0RG0LA_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6150_10 : ~halts (TM_from_str "1RB0RF_0LC1RD_1LA1LC_1RA1RE_0RB0RG_---0LA_1LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6150_11 : ~halts (TM_from_str "1RB0RF_0LC1RD_1LA1LC_1RA1RE_0RB0RG_---0LA_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6150_12 : ~halts (TM_from_str "1RB0RF_0LC1RD_1LA1LC_1RF1RE_0RA0RG_0LD0LA_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101101 d1a=1 *)
Lemma sbc7_6150_13 : ~halts (TM_from_str "1RB0RF_0LC1RD_1LE1LD_0RE0LG_1RA1RF_1RB---_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_6150_14 : ~halts (TM_from_str "1RB0RF_0LC1RD_1LG0RD_1RE---_1LA0RA_0LC1LB_0RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
