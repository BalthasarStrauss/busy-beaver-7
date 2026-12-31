(* SBC7_12011.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12011) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12011_00 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_1LE1RG_1LF0RF_0LB0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RA1RD_1RE1LG_1RF0LF_0RB0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12011_01 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1RD_1LF0LE_0LF1RD_0LB0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RA1LD_1RF0RE_0RF1LD_0RB0RG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_12011_02 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_0RD1LE_1RA0LG_0LC0RB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_12011_03 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_0RD1LE_1RA0LG_1LC0RB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_12011_04 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_0RD1LE_1RA0LG_1LC0RB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_12011_05 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_0RD1LE_1RA1LG_0LC0RB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_12011_06 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_0RD1LE_1RA1LG_1LC0RB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=110 d1a=- *)
Lemma sbc7_12011_07 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_1LE1LG_0RB---_1LC0RB_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_12011_08 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_1RE1LB_---1RF_0LC0RG_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_12011_09 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_1RE1LB_---1RF_0LC0RG_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_12011_10 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_1RE1LB_---1RF_0LC0RG_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_12011_11 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_1RE1LB_---1RF_1LC0RG_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_12011_12 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_1RE1LB_---1RF_1LC0RG_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_12011_13 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_1RE1LB_---1RF_1LC0RG_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12011_14 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LC_0RE0LA_1LG0RF_0LE1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD0RC_0LE0RA_1RG0LF_0RE1LG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
