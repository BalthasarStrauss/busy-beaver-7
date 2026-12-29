(* SBC7_5008.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5008) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5008_00 : ~halts (TM_from_str "1RB0RB_1LC0RF_1RE0LD_1LC1LD_0RG1RF_1RC1RA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5008_01 : ~halts (TM_from_str "1RB0RB_1LC0RF_1RE0LD_1LC1LD_0RG1RF_1RC1RA_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5008_02 : ~halts (TM_from_str "1RB0RB_1LC0RF_1RE0LD_1LC1LD_0RG1RF_1RC1RA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5008_03 : ~halts (TM_from_str "1RB0RB_1LC0RF_1RE0LD_1LC1LD_0RG1RF_1RC1RA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5008_04 : ~halts (TM_from_str "1RB0RB_1LC0RF_1RE0LD_1LC1LD_1RG1RF_1RC1RA_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5008_05 : ~halts (TM_from_str "1RB0RB_1LC0RG_---0LD_1LE1LD_1RF0LD_1LC1RG_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5008_06 : ~halts (TM_from_str "1RB0RB_1LC0RG_---0LD_1LE1LD_1RF0LD_1LE1RG_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5008_07 : ~halts (TM_from_str "1RB0RB_1LC0RG_0LF1RD_---0LE_1RA0LC_0RG1LB_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LG_0RF1LD_---0RE_1LA0RC_0LG1RB_1RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5008_08 : ~halts (TM_from_str "1RB0RB_1LC0RG_0LF1RD_---0LE_1RA0LC_0RG1LB_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LG_0RF1LD_---0RE_1LA0RC_0LG1RB_1RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5008_09 : ~halts (TM_from_str "1RB0RB_1LC0RG_0LF1RD_0LB0RE_1RC0RB_0LA0RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5008_10 : ~halts (TM_from_str "1RB0RB_1LC0RG_0LF1RD_0LB0RE_1RC1RF_0LA0RB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_5008_11 : ~halts (TM_from_str "1RB0RB_1LC0RG_0LG0RD_0LA1RE_0RF0LE_1RD0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5008_12 : ~halts (TM_from_str "1RB0RB_1LC0RG_0LG1RD_1RF0LE_1LD1LE_---1RG_1RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5008_13 : ~halts (TM_from_str "1RB0RB_1LC0RG_1LD1RC_0RA1LE_1LF0LF_1LB1LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LG_1RD1LC_0LA1RE_1RF0RF_1RB1RE_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5008_14 : ~halts (TM_from_str "1RB0RB_1LC0RG_1LF0RD_---0LE_0LC1LB_1RA1RD_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LG_1RF0LD_---0RE_0RC1RB_1LA1LD_1RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
