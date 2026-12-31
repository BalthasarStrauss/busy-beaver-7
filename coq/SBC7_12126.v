(* SBC7_12126.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12126) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12126_00 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB0LG_1RE1LD_1RA1LB_0RE0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12126_01 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB0RA_---1RE_1LF1RE_0LC1LG_1RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RD_1RB0LA_---1LE_1RF1LE_0RC1RG_1LD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12126_02 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB0RA_---1RE_1LF1RE_0LC1LG_1RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RD_1RB0LA_---1LE_1RF1LE_0RC1RG_1LE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_12126_03 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB0RA_1LC0LE_1LD1LG_1RC1RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RD_1RB0LA_1RC0RE_1RD1RG_1LC1LD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12126_04 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB0RA_1RD1LE_1LB1LE_1RC0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12126_05 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB0RA_1RF0LE_1LB1LE_1RE0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_12126_06 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB0RE_1LC0LB_1LF0RB_1RG---_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RD_1RB0LE_1RC0RB_1RF0LB_1LG---_1LC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12126_07 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB0RE_1LG1LB_1RA---_1RA0RA_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=111 d1a=- *)
Lemma sbc7_12126_08 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB0RE_1RF0LE_0LD1LB_1RG---_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G F (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [1;1;1] [0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12126_09 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB0RG_0LE1LD_1RE1RA_1LG1LC_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_12126_10 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB1LA_1LC1LE_1LB0LG_1RC0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RD_1RB1RA_1RC1RE_1RB0RG_1LC0LF_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F D A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12126_11 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB1LB_1RE1LD_1RA1LB_0RA0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=101001 d1a=101 *)
Lemma sbc7_12126_12 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB1LE_0LG1LC_0LC0LA_1LF0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RD_1RB1RE_0RG1RC_0RC0RA_1RF0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [1;0;1;0;0;1] [0;1;0;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=101001 d1a=101 *)
Lemma sbc7_12126_13 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB1LE_1LG1LC_0LC0LA_1LF0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RD_1RB1RE_1RG1RC_0RC0RA_1RF0LA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [1;0;1;0;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=11111 *)
Lemma sbc7_12126_14 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB1LF_1LF1RE_0RA---_1LC0LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RD_1RB1RF_1RF1LE_0LA---_1RC0RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1;1] [1;0;1] 15000%N. Qed.
