(* SBC7_4545.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4545) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4545_00 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RA_1RC0LE_1LD0LE_0RC---_1LG1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4545_01 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RA_1RC0LE_1LD0LE_0RC---_1LG1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4545_02 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RA_1RC0LE_1LD0LE_0RG---_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4545_03 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RA_1RC0LE_1LD0LE_1RA---_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_4545_04 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RA_1RC0LE_1LF0LC_0RC0LG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4545_05 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RB_0RB0LE_1LA0RA_1RD---_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0LB_0LB0RE_1RA0LA_1LD---_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4545_06 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RB_0RB0LE_1LA0RA_1RD---_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0LB_0LB0RE_1RA0LA_1LD---_0RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=111110 d1a=- *)
Lemma sbc7_4545_07 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RB_1LF0LE_0RA1LD_0LB0LA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;1;0] [1;1;1;1;1;0] [1;1;0;1;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=111110 d1a=- *)
Lemma sbc7_4545_08 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RB_1LF0LE_0RA1LD_0LB0LA_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;1;0] [1;1;1;1;1;0] [1;1;0;1;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=111110 d1a=- *)
Lemma sbc7_4545_09 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RB_1LF0LE_0RA1LD_0LB0LA_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;1;0] [1;1;1;1;1;0] [1;1;0;1;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_4545_10 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RD_0LA0RE_---1LA_1LD0RA_1LD0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_4545_11 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RD_0RB0LE_1RF1LA_0LA---_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_4545_12 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RD_0RB0LE_1RF1LA_0LA---_1LD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4545_13 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RE_1LA1LE_0RC0LE_---1RB_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0LE_1RA1RE_0LC0RE_---1LB_0RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_4545_14 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RF_1RC1LE_1LA1LD_---1RG_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0LF_1LC1RE_1RA1RD_---1LG_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G G D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.
