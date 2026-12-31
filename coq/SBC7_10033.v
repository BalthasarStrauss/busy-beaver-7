(* SBC7_10033.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10033) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_10033_00 : ~halts (TM_from_str "1RB1LF_1LC1RC_1RG1RD_0RE1LE_1RA0LD_---0LE_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_10033_01 : ~halts (TM_from_str "1RB1LF_1LC1RD_---0LD_0RE1LE_0LF0RA_1RA0RG_1LF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_10033_02 : ~halts (TM_from_str "1RB1LF_1LC1RD_---0LD_0RE1LE_0LF0RA_1RG1LC_1RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10033_03 : ~halts (TM_from_str "1RB1LF_1LC1RD_---1RB_1RE1LD_1LF1RG_0LB0LA_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000 d1=001 d1a=001 *)
Lemma sbc7_10033_04 : ~halts (TM_from_str "1RB1LF_1LC1RD_0LA0RD_0RB1LE_1LA0RE_0LA0LG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E E (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0;0] [0;0;1] [1;1;1] [0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000 d1=001 d1a=001 *)
Lemma sbc7_10033_05 : ~halts (TM_from_str "1RB1LF_1LC1RD_0LA1LA_0RB1LE_1LA0RE_0LA0LG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E E (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0;0] [0;0;1] [1;1;1] [0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10033_06 : ~halts (TM_from_str "1RB1LF_1LC1RD_0LA1RD_0RE0LC_1LC0RC_0LD1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LD_0RA1LD_0LE0RC_1RC0LC_0RD1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10033_07 : ~halts (TM_from_str "1RB1LF_1LC1RD_0LD0LD_1RE0LA_0RB1LG_0LD0RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10033_08 : ~halts (TM_from_str "1RB1LF_1LC1RD_0LD0LD_1RE0LA_0RB1LG_0RD0RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10033_09 : ~halts (TM_from_str "1RB1LF_1LC1RD_0RA0LD_1RE0LA_0RB1LG_0LD0RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10033_10 : ~halts (TM_from_str "1RB1LF_1LC1RD_0RA0RD_0RB0LE_0LF0RG_0LG---_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1LD_0LA0LD_0LB0RE_0RF0LG_0RG---_1LD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000 d1=001 d1a=001 *)
Lemma sbc7_10033_11 : ~halts (TM_from_str "1RB1LF_1LC1RD_0RA0RD_0RB1LE_1LA0RE_0LA0LG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E E (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0;0] [0;0;1] [1;1;1] [0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000 d1=001 d1a=001 *)
Lemma sbc7_10033_12 : ~halts (TM_from_str "1RB1LF_1LC1RD_0RA1LA_0RB1LE_1LA0RE_0LA0LG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E E (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0;0] [0;0;1] [1;1;1] [0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10033_13 : ~halts (TM_from_str "1RB1LF_1LC1RD_0RA1RD_0RF0LE_1RG1LC_0LE0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10033_14 : ~halts (TM_from_str "1RB1LF_1LC1RD_0RD0LD_1RE0LA_0RB1LG_0LD0RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
