(* SBC7_12339.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12339) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_12339_00 : ~halts (TM_from_str "1RB1RG_1LC0LG_1LD0LB_1RE0LF_---0RF_1RA0RD_0RF1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;1;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1101 d1a=- *)
Lemma sbc7_12339_01 : ~halts (TM_from_str "1RB1RG_1LC0LG_1RF1LD_0LE0LB_1LC1LE_---0RA_1RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RG_1LF1RD_0RE0RB_1RC1RE_---0LA_1LG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12339_02 : ~halts (TM_from_str "1RB1RG_1LC0RA_---0LD_0LE1LD_1RF1RG_1RE1RB_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12339_03 : ~halts (TM_from_str "1RB1RG_1LC0RA_---0LD_0LE1LD_1RF1RG_1RE1RB_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_12339_04 : ~halts (TM_from_str "1RB1RG_1LC0RA_---0LD_1LE1LD_1RB0LF_1LD0RA_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_---0RD_1RE1RD_1LB0RF_1RD0LA_0RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_12339_05 : ~halts (TM_from_str "1RB1RG_1LC0RA_---0LD_1LE1LD_1RB0LF_1LD0RE_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_---0RD_1RE1RD_1LB0RF_1RD0LE_0RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_12339_06 : ~halts (TM_from_str "1RB1RG_1LC0RA_---0LD_1LE1LD_1RF0LF_1LD0RA_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_---0RD_1RE1RD_1LF0RF_1RD0LA_0RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12339_07 : ~halts (TM_from_str "1RB1RG_1LC0RA_---0LD_1LE1LF_0RD0LF_1LA0LG_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_---0RD_1RE1RF_0LD0RF_1RA0RG_0LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12339_08 : ~halts (TM_from_str "1RB1RG_1LC0RA_---0LD_1LE1LF_1RD0LF_1LA0LG_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_---0RD_1RE1RF_1LD0RF_1RA0RG_0LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=101 *)
Lemma sbc7_12339_09 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LB0LD_1LE1LF_0RD0LF_1LA---_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0RB0RD_1RE1RF_0LD0RF_1RA---_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12339_10 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LC0LD_1LE1RC_1RB0LF_1LD0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0RC0RD_1RE1LC_1LB0RF_1RD0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12339_11 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LC0LD_1LE1RC_1RB0LF_1LD0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0RC0RD_1RE1LC_1LB0RF_1RD0LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12339_12 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LC0LD_1LE1RC_1RB0LF_1LD0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0RC0RD_1RE1LC_1LB0RF_1RD0LE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12339_13 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LC0LD_1LE1RC_1RB0LF_1LD0RE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0RC0RD_1RE1LC_1LB0RF_1RD0LE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12339_14 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LC0LD_1LE1RC_1RB0LF_1LD1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0RC0RD_1RE1LC_1LB0RF_1RD1LG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
