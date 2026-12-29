(* SBC7_4537.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4537) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_4537_00 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD1LC_1RF0LE_1LC0RD_1RG0RB_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LD_1RD1RC_1LF0RE_1RC0LD_1LG0LB_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0010 d1a=1 *)
Lemma sbc7_4537_01 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD1LG_1RF0LE_1LC0RD_0RA0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LD_1RD1RG_1LF0RE_1RC0LD_0LA0LB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=0010 d1a=- *)
Lemma sbc7_4537_02 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD1RF_1RB1LE_---0LA_1RA0LD_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LD_1RD1LF_1LB1RE_---0RA_1LA0RD_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0011 d1=0010 d1a=- *)
Lemma sbc7_4537_03 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD1RF_1RB1LE_---0LA_1RD0LD_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LD_1RD1LF_1LB1RE_---0RA_1LD0RD_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4537_04 : ~halts (TM_from_str "1RB0LG_1RC0RE_0LC1LD_1LF0RB_1RD0LB_0RA0LB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4537_05 : ~halts (TM_from_str "1RB0LG_1RC0RE_0LC1LD_1LF0RB_1RD1RD_0RA0LB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_4537_06 : ~halts (TM_from_str "1RB0LG_1RC0RE_0LD---_1LA1LD_1RG0RF_1RB1LC_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LE_0RD---_1RA1RD_1LG0LF_1LB1RC_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_4537_07 : ~halts (TM_from_str "1RB0LG_1RC0RE_0LD---_1LA1LD_1RG0RF_1RB1LC_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LE_0RD---_1RA1RD_1LG0LF_1LB1RC_1LC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4537_08 : ~halts (TM_from_str "1RB0LG_1RC0RE_0LD0LA_0RF1LE_1LC0RF_1LA0RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LE_0RD0RA_0LF1RE_1RC0LF_1RA0LF_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4537_09 : ~halts (TM_from_str "1RB0LG_1RC0RE_0LD0LA_1RF1LE_1LC1RF_0RE1LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LE_0RD0RA_1LF1RE_1RC1LF_0LE1RB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_4537_10 : ~halts (TM_from_str "1RB0LG_1RC0RE_0LD0LE_0LA1LC_1RF1LD_0RB1RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LE_0RD0RE_0RA1RC_1LF1RD_0LB1LC_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F A D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_4537_11 : ~halts (TM_from_str "1RB0LG_1RC0RE_0LD0LE_0LA1LC_1RF1LD_0RB1RC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LE_0RD0RE_0RA1RC_1LF1RD_0LB1LC_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F A D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4537_12 : ~halts (TM_from_str "1RB0LG_1RC0RE_0LD1RB_0LA1LD_1RF0RC_0RB0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4537_13 : ~halts (TM_from_str "1RB0LG_1RC0RE_0LD1RB_0LA1LD_1RF0RC_0RB0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4537_14 : ~halts (TM_from_str "1RB0LG_1RC0RE_0RD---_1LA0RE_1RF0LD_1RD0RC_1LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
