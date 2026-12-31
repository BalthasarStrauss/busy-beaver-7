(* SBC7_12454.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12454) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12454_00 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB---_1LE0RB_1RF1LD_1RA1LF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1111 *)
Lemma sbc7_12454_01 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB---_1LG1LE_1LF0LD_1RA1RF_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_12454_02 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB---_1RC1LE_1LF0LD_1RA1RF_0RF1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_12454_03 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB---_1RC1LE_1LF0LD_1RA1RF_0RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_12454_04 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB---_1RC1LE_1LF0LD_1RA1RF_0RF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12454_05 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB---_1RF1LE_0LD0RF_0RA0LA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12454_06 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB---_1RF1LE_0LD0RF_0RA1LA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12454_07 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB---_1RF1LE_0LD0RF_0RA1LA_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12454_08 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB---_1RF1LE_0LD1LE_1RA0RA_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12454_09 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB---_1RF1LE_1LF1LB_1RA1LF_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12454_10 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB---_1RF1LE_1RF1LB_1RA1LF_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12454_11 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB0LG_1RE1LC_0RF1RD_0RA0RE_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12454_12 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB0RE_1LF1LB_1RA1LE_---1RE_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_12454_13 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB0RF_1RF1LE_0LD0LF_0RA1LD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D F G (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12454_14 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB1LB_1RE1LC_0RF0LA_0RA0RE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
