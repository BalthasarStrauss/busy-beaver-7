(* SBC7_6908.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6908) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6908_00 : ~halts (TM_from_str "1RB0RG_1RC1LE_0RD---_1RE1RF_0LB1LE_1LD0RA_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6908_01 : ~halts (TM_from_str "1RB0RG_1RC1LE_0RD0LC_1LE1RF_0LB0LA_0RA---_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6908_02 : ~halts (TM_from_str "1RB0RG_1RC1LE_0RD0LC_1LE1RF_0LB0LA_1LD0RA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6908_03 : ~halts (TM_from_str "1RB0RG_1RC1LE_0RD0LE_1LE1RF_0LB1LC_0RA0LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6908_04 : ~halts (TM_from_str "1RB0RG_1RC1LE_0RD0LE_1LE1RF_0LB1RF_0RA0LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6908_05 : ~halts (TM_from_str "1RB0RG_1RC1LE_0RD0LF_1LE1RF_0LB1RC_0RA0LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6908_06 : ~halts (TM_from_str "1RB0RG_1RC1LE_0RD0RA_1RE0LF_1RF0RB_1LD1LC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6908_07 : ~halts (TM_from_str "1RB0RG_1RC1LE_0RD0RD_1RE1RA_1LB1RF_---0LB_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6908_08 : ~halts (TM_from_str "1RB0RG_1RC1LE_0RD0RD_1RE1RA_1LB1RF_---0LB_0LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=00 d1=10 d1a=11 *)
Lemma sbc7_6908_09 : ~halts (TM_from_str "1RB0RG_1RC1LE_0RD0RF_0LE0LD_1LB0LA_1RA0RC_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [1;0] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6908_10 : ~halts (TM_from_str "1RB0RG_1RC1LE_0RD1LA_1RE1RB_0LB1RF_1RA0LB_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6908_11 : ~halts (TM_from_str "1RB0RG_1RC1LE_0RD1LC_0RE0RA_1LF1RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RE_0LD1RC_0LE0LA_1RF1LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6908_12 : ~halts (TM_from_str "1RB0RG_1RC1LE_0RD1LD_0RE0RA_1LF1RC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RE_0LD1RD_0LE0LA_1RF1LC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6908_13 : ~halts (TM_from_str "1RB0RG_1RC1LE_0RD1LF_1LE1RB_0LB0RC_1RA0RE_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6908_14 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD---_1LA1RE_0RA0LF_1RG1LF_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
