(* SBC7_14927.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14927) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_14927_00 : ~halts (TM_from_str "1RB0RE_1LC1LE_1RD0LD_1LC0LB_1RF0LA_---0RG_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_1LD0RD_1RC0RB_1LF0RA_---0LG_1LA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C E [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_14927_01 : ~halts (TM_from_str "1RB0RE_1LC1LE_1RD1LC_1RA0LB_1RA1LF_0LG---_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_1LD1RC_1LA0RB_1LA1RF_0RG---_0RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C G [1] [1] [0;1;0] [1] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_14927_02 : ~halts (TM_from_str "1RB0RE_1LC1LE_1RD1LC_1RA0LB_1RA1LF_0LG---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_1LD1RC_1LA0RB_1LA1RF_0RG---_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C G [1] [1] [0;1;0] [1] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_14927_03 : ~halts (TM_from_str "1RB0RE_1LC1LE_1RD1LC_1RC0LB_1RA1LF_0LG---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_1LD1RC_1LC0RB_1LA1RF_0RG---_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C G [1] [1] [0;1;0] [1] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14927_04 : ~halts (TM_from_str "1RB0RE_1LC1LE_1RE0LD_0LC1RB_0RB1RF_---1RG_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14927_05 : ~halts (TM_from_str "1RB0RE_1LC1LE_1RE0LD_0LC1RB_0RB1RF_---1RG_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14927_06 : ~halts (TM_from_str "1RB0RE_1LC1LE_1RE0LD_0LC1RB_0RB1RF_---1RG_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14927_07 : ~halts (TM_from_str "1RB0RE_1LC1LE_1RE0LD_0LC1RB_1RA1RF_---1RG_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14927_08 : ~halts (TM_from_str "1RB0RE_1LC1LE_1RE0LD_0LC1RB_1RA1RF_---1RG_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14927_09 : ~halts (TM_from_str "1RB0RE_1LC1LE_1RE0LD_0LC1RB_1RA1RF_---1RG_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_14927_10 : ~halts (TM_from_str "1RB0RE_1LC1LE_1RE1LD_1LE---_0LB1LF_1RF0RG_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_1LE1RD_1RE---_0RB1RF_1LF0LG_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A B E [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14927_11 : ~halts (TM_from_str "1RB0RE_1LC1LE_1RF1RD_0RA0LE_0RC1LB_0RD0RG_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B D E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14927_12 : ~halts (TM_from_str "1RB0RE_1LC1LE_1RF1RD_0RA0LE_0RC1LB_0RG0RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B D E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14927_13 : ~halts (TM_from_str "1RB0RE_1LC1LE_1RG1LD_1RE0LF_0LA1RC_0RC1LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A C [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14927_14 : ~halts (TM_from_str "1RB0RE_1LC1LF_0RF0LD_1LE---_1RB0LG_1LD1RG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RF_0LF0RD_1RE---_1LB0RG_1RD1LG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
