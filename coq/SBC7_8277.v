(* SBC7_8277.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8277) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8277_00 : ~halts (TM_from_str "1RB1LD_1LC1RE_1RA1LC_0RG0LC_0RB0RF_1RD0RB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8277_01 : ~halts (TM_from_str "1RB1LD_1LC1RE_1RA1LC_1RG0LC_0RB0RF_1RD0RB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8277_02 : ~halts (TM_from_str "1RB1LD_1LC1RE_1RA1LC_1RG0LC_0RB0RF_1RD0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8277_03 : ~halts (TM_from_str "1RB1LD_1LC1RE_1RA1LC_1RG0LC_0RB0RF_1RD0RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8277_04 : ~halts (TM_from_str "1RB1LD_1LC1RE_1RA1LC_1RG0LC_0RB0RF_1RD0RB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8277_05 : ~halts (TM_from_str "1RB1LD_1LC1RE_1RA1LC_1RG0LC_0RB0RF_1RD0RB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8277_06 : ~halts (TM_from_str "1RB1LD_1LC1RE_1RA1RD_0RF0LE_1RF1LC_0RB0LG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_8277_07 : ~halts (TM_from_str "1RB1LD_1LC1RE_1RF1RD_1LA1LB_---0LA_0RG1RF_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8277_08 : ~halts (TM_from_str "1RB1LD_1LC1RF_---0LD_1LE0RA_1LA0LG_0LD1LG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LF_---0RD_1RE0LA_1RA0RG_0RD1RG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8277_09 : ~halts (TM_from_str "1RB1LD_1LC1RF_---0RD_1RE0LD_1LA0RB_1RB0RG_0LG0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8277_10 : ~halts (TM_from_str "1RB1LD_1LC1RF_---1LD_1RE0LD_1LA0RB_1RB0RG_0LG0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_8277_11 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LA1RC_1LG1LE_1RF---_0RD0RB_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LF_0RA1LC_1RG1RE_1LF---_0LD0LB_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_8277_12 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LA1RD_0LA0RE_1RF0LB_0RG---_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_8277_13 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LA1RD_0LA0RE_1RF0LB_0RG---_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_8277_14 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LA1RD_0LA0RE_1RF0LB_0RG---_1RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
