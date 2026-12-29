(* SBC7_6053.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6053) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_6053_00 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB1RF_---0LE_1LB1RE_1RG0RF_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6053_01 : ~halts (TM_from_str "1RB0RE_1RC0LD_1RD---_1RE1LG_0RF1RA_1LA1RF_1RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6053_02 : ~halts (TM_from_str "1RB0RE_1RC0LD_1RD0RC_1LE1LE_1LB0LF_0RG0RA_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_6053_03 : ~halts (TM_from_str "1RB0RE_1RC0LD_1RD0RG_1LE0RB_0LA0LF_1LB0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_6053_04 : ~halts (TM_from_str "1RB0RE_1RC0LD_1RD0RG_1LE0RB_0LA0LF_1LF0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110101 d1=010101 d1a=- *)
Lemma sbc7_6053_05 : ~halts (TM_from_str "1RB0RE_1RC0LD_1RD1RA_1LE0RB_0LF1LD_1LB1LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RD_1LD1LA_1RE0LB_0RF1RD_1RB1RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;1;0;1] [0;1;0;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110101 d1=010101 d1a=- *)
Lemma sbc7_6053_06 : ~halts (TM_from_str "1RB0RE_1RC0LD_1RD1RA_1LE0RB_0LF1RF_1LB1LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RD_1LD1LA_1RE0LB_0RF1LF_1RB1RG_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;1;0;1] [0;1;0;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_6053_07 : ~halts (TM_from_str "1RB0RE_1RC0LD_1RD1RG_1LE0RB_0LF0LB_1RB1LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6053_08 : ~halts (TM_from_str "1RB0RE_1RC0LE_0LD---_0LB1RE_0RF0LD_1LD1RG_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6053_09 : ~halts (TM_from_str "1RB0RE_1RC0LE_0LD---_0LB1RE_0RF0LD_1LD1RG_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6053_10 : ~halts (TM_from_str "1RB0RE_1RC0LE_0LD---_0LB1RE_0RF0LD_1LD1RG_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6053_11 : ~halts (TM_from_str "1RB0RE_1RC0LE_0LD---_0LB1RE_0RF0LD_1LD1RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6053_12 : ~halts (TM_from_str "1RB0RE_1RC0LE_0LD---_0LB1RE_0RF0LD_1LD1RG_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6053_13 : ~halts (TM_from_str "1RB0RE_1RC0LE_0LD---_0LB1RE_0RF0LD_1LD1RG_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6053_14 : ~halts (TM_from_str "1RB0RE_1RC0LE_0LD---_0LB1RE_0RF0LD_1LD1RG_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
