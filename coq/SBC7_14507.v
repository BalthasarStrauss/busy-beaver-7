(* SBC7_14507.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14507) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14507_00 : ~halts (TM_from_str "1RB0RA_1LC0RG_0RE0LD_0LB0LE_1RG0LF_1RA---_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14507_01 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LE0LD_0LC---_1LF0LA_1RB1RE_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LG_1RE0RD_0RC---_1RF0RA_1LB1LE_1LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_14507_02 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RA0LD_1LE---_0LF1LC_0RA0RD_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [1;0;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_14507_03 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RF0LD_1LE---_0LF0LC_0RA0RD_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [1;0;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14507_04 : ~halts (TM_from_str "1RB0RA_1LC1LC_1LF1RD_---0RE_1RF0RC_1RG0LB_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A E [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14507_05 : ~halts (TM_from_str "1RB0RA_1LC1LD_0LD0LB_0LE0RD_1RA0LF_0LB1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_0RD0RB_0RE0LD_1LA0RF_0RB1RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14507_06 : ~halts (TM_from_str "1RB0RA_1LC1LD_0RB0LD_1LE0LF_1RA0LG_0RE---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_0LB0RD_1RE0RF_1LA0RG_0LE---_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14507_07 : ~halts (TM_from_str "1RB0RA_1LC1LD_0RB0LD_1LE0LF_1RA0LG_0RE---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_0LB0RD_1RE0RF_1LA0RG_0LE---_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14507_08 : ~halts (TM_from_str "1RB0RA_1LC1LD_0RB0LD_1LE0LF_1RA0LG_0RE---_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_0LB0RD_1RE0RF_1LA0RG_0LE---_0RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14507_09 : ~halts (TM_from_str "1RB0RA_1LC1LD_0RB0LD_1LE0LG_1RF0LF_0LC0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_0LB0RD_1RE0RG_1LF0RF_0RC0LA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14507_10 : ~halts (TM_from_str "1RB0RA_1LC1LD_0RB0LD_1LE0RF_1RA0LG_---1LE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_0LB0RD_1RE0LF_1LA0RG_---1RE_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14507_11 : ~halts (TM_from_str "1RB0RA_1LC1LD_0RB0LD_1LE0RF_1RA0LG_---1LE_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_0LB0RD_1RE0LF_1LA0RG_---1RE_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14507_12 : ~halts (TM_from_str "1RB0RA_1LC1LD_0RB0LD_1LE0RF_1RA0LG_---1LE_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_0LB0RD_1RE0LF_1LA0RG_---1RE_0RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14507_13 : ~halts (TM_from_str "1RB0RA_1LC1LD_0RB0LD_1LE1RF_1RF0LG_---0RA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_0LB0RD_1RE1LF_1LF0RG_---0LA_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14507_14 : ~halts (TM_from_str "1RB0RA_1LC1LD_0RB0LD_1LE1RF_1RF0LG_---0RA_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_0LB0RD_1RE1LF_1LF0RG_---0LA_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
