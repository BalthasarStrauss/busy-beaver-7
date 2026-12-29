(* SBC7_7733.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7733) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7733_00 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD---_1RE1LF_1LD1RE_1LB0LD_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD---_1LE1RF_1RD1LE_1RB0RD_0LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7733_01 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD---_1RE1LF_1LD1RE_1LB0LD_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD---_1LE1RF_1RD1LE_1RB0RD_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7733_02 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD0RB_0LE---_1RF0LF_0RC0LD_1RE0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7733_03 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD0RB_1LE0RE_0LF0LC_1LB0RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD0LB_1RE0LE_0RF0RC_1RB0LA_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7733_04 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD1RE_0LE0RB_1RF0LF_0RC1LD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7733_05 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD---_1LE1RD_1RD1LF_1LB0LE_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD---_1RE1LD_1LD1RF_1RB0RE_0RF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7733_06 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD---_1LE1RD_1RD1LF_1LB0LE_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD---_1RE1LD_1LD1RF_1RB0RE_1RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7733_07 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD---_1LE1RD_1RD1LF_1LB0LE_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD---_1RE1LD_1LD1RF_1RB0RE_1RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7733_08 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD---_1LF0LE_0LA1LD_1LB0RB_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD---_1RF0RE_0RA1RD_1RB0LB_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7733_09 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD---_1LF0LE_0LA1LD_1LB0RB_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD---_1RF0RE_0RA1RD_1RB0LB_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7733_10 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD---_1LF0LE_0LA1LD_1LB0RG_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD---_1RF0RE_0RA1RD_1RB0LG_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7733_11 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD---_1LF0LE_0LA1LD_1LB1LB_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD---_1RF0RE_0RA1RD_1RB1RB_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_7733_12 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD---_1LF0LE_1LC1LD_1LB0RD_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD---_1RF0RE_1RC1RD_1RB0LD_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D C (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7733_13 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD---_1RF1LE_1LB0LD_1LD1RF_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD---_1LF1RE_1RB0RD_1RD1LF_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7733_14 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD---_1RF1LE_1LB0LD_1LD1RF_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD---_1LF1RE_1RB0RD_1RD1LF_1RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
