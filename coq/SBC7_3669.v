(* SBC7_3669.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3669) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3669_00 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD---_1RF1RE_1LA1LE_1LG0RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_3669_01 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD---_1RG0RA_1LF0RA_1LA0LF_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD---_1LG0LA_1RF0LA_1RA0RF_0LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1001 d1a=- *)
Lemma sbc7_3669_02 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD---_1RG0RA_1LF0RA_1LA0LF_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD---_1LG0LA_1RF0LA_1RA0RF_1LA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3669_03 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0RA_0RC0LA_1LF---_1RC0LG_1LF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3669_04 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0RA_0RC0LA_1LF---_1RC0LG_1LF0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3669_05 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0RA_0RC0LA_1LF---_1RG0LF_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3669_06 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0RA_0RC0LA_1LF0LG_1RC0LE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3669_07 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0RA_1RB0LE_0LC0LF_1LE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD0LA_1LB0RE_0RC0RF_1RE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_3669_08 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0RA_1RF1LA_1LD0LG_1RB0RF_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A F B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_3669_09 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0RA_1RF1LA_1LD1LG_1RB0RF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A F B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_3669_10 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0RD_1RB0LE_0LC0LF_1LE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD0LD_1LB0RE_0RC0RF_1RE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_3669_11 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0RE_1RF1LA_1LD0LG_1RB0RF_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A F B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_3669_12 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0RE_1RF1LA_1LD1LG_1RB0RF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A F B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3669_13 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0RG_0LG1RE_1LA1RF_1LA---_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3669_14 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0RG_1RC1RE_1LA1RF_0LD---_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
