(* SBC7_10577.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10577) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10577_00 : ~halts (TM_from_str "1RB1RA_1RC0LD_0LB1RF_---1LE_0LA1LE_0RA0RG_1RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10577_01 : ~halts (TM_from_str "1RB1RA_1RC0LD_0LB1RF_---1LE_0LA1LE_0RE0RG_1RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10577_02 : ~halts (TM_from_str "1RB1RA_1RC0LD_0LB1RF_---1LE_0LA1LE_1RB0RG_1RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10577_03 : ~halts (TM_from_str "1RB1RA_1RC0LD_0LB1RF_0RE1LD_---1LF_0LA0RG_1RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10577_04 : ~halts (TM_from_str "1RB1RA_1RC0LD_0LD1RE_0LA1LD_0RG0RF_1RA0RC_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 1%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10577_05 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB---_0LE1LD_1RE1RF_0LA0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_10577_06 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB0RD_0RG1RE_0LF---_1RD1LG_0LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10577_07 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB0RE_1LB0LD_1RF0LB_1LA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10577_08 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB0RE_1LB0LD_1RF0LB_1RA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10577_09 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB0RE_1LB0LD_1RF0LC_1RA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10577_10 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB0RE_1LB0LD_1RF0LD_1LA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10577_11 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB0RE_1LB0LD_1RF0LD_1RA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10577_12 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB0RE_1LB0LD_1RF0RF_1LA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10577_13 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB0RE_1LC0LB_1LG0RF_1RC---_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB0LE_1RC0RB_1RG0LF_1LC---_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10577_14 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB0RE_1LC0LB_1LG0RF_1RC---_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0RD_1RB0LE_1RC0RB_1RG0LF_1LC---_1RG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.
