(* SBC7_14931.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14931) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_14931_00 : ~halts (TM_from_str "1RB0RE_1LC1RE_---1LD_1RA0LG_1RA0LF_1LE1LD_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_---1RD_1LA0RG_1LA0RF_1RE1RD_0RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F G [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14931_01 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LD0LC_1LA1LF_0RB1LA_0LC0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_0RD0RC_1RA1RF_0LB1RA_0RC0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14931_02 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RA0LD_1LA---_0LF1LG_0LC0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_0LA0RD_1RA---_0RF1RG_0RC0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14931_03 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RA0LD_1LA---_0LF1LG_0LC0RA_0LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_0LA0RD_1RA---_0RF1RG_0RC0LA_0RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14931_04 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RA0LD_1LA---_0LF1LG_0LC0RA_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_0LA0RD_1RA---_0RF1RG_0RC0LA_0RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14931_05 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RA0LD_1LA---_0LF1LG_0LC0RF_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_0LA0RD_1RA---_0RF1RG_0RC0LF_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14931_06 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RA0LD_1LA---_0LF1LG_0LC0RF_0LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_0LA0RD_1RA---_0RF1RG_0RC0LF_0RF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14931_07 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RA0LD_1LA---_0LF1LG_0LC0RF_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_0LA0RD_1RA---_0RF1RG_0RC0LF_0RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14931_08 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RA0LD_1LA---_0LF1LG_0LC0RF_1RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_0LA0RD_1RA---_0RF1RG_0RC0LF_1LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14931_09 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RA0LD_1LA1RD_1RF0LB_1RC1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14931_10 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RA0LD_1LA1RD_1RF0LF_0LG1RC_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14931_11 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RA0LD_1LA1RD_1RF0LF_1LG1RC_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G C E [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1111 d1a=- *)
Lemma sbc7_14931_12 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RB1LD_1RA0LD_1LF0RC_0LA0LG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [0] [0] [1] [0] [1;0;1;0] [1;1;1;1] [1;1;1;1] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_14931_13 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LE1LD_1RA0LF_1RA0LC_0LG1LC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RE1RD_1LA0RF_1LA0RC_0RG1RC_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A C F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_14931_14 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LE1LD_1RA0LF_1RA0LC_0LG1LC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RE1RD_1LA0RF_1LA0RC_0RG1RC_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A C F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.
