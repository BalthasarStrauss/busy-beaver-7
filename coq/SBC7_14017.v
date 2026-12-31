(* SBC7_14017.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14017) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14017_00 : ~halts (TM_from_str "1RB0LE_1LC0RC_0LF1RD_0RB0LA_0LF---_1LG1LB_1RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_0RF1LD_0LB0RA_0RF---_1RG1RB_1LF1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14017_01 : ~halts (TM_from_str "1RB0LE_1LC0RC_0LF1RD_0RB0LA_0LF---_1RG1LB_0LG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_0RF1LD_0LB0RA_0RF---_1LG1RB_0RG1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C B E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14017_02 : ~halts (TM_from_str "1RB0LE_1LC0RC_0LF1RD_0RB0RE_0LF1LG_1RD1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_0RF1LD_0LB0LE_0RF1RG_1LD1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C B E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14017_03 : ~halts (TM_from_str "1RB0LE_1LC0RC_0LF1RD_0RB1RE_0LF1LG_1RD1LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_0RF1LD_0LB1LE_0RF1RG_1LD1RB_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14017_04 : ~halts (TM_from_str "1RB0LE_1LC0RC_0LG1RD_0RB0LA_0LF---_0RC1RC_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_0RG1LD_0LB0RA_0RF---_0LC1LC_1RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14017_05 : ~halts (TM_from_str "1RB0LE_1LC0RC_0LG1RD_0RB0LA_0LF---_0RC1RC_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_0RG1LD_0LB0RA_0RF---_0LC1LC_1LD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C B E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14017_06 : ~halts (TM_from_str "1RB0LE_1LC0RC_0LG1RD_0RB0LA_0LF---_0RD1RC_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_0RG1LD_0LB0RA_0RF---_0LD1LC_1LD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14017_07 : ~halts (TM_from_str "1RB0LE_1LC0RC_0LG1RD_0RB0LA_0LF---_1RD1RC_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_0RG1LD_0LB0RA_0RF---_1LD1LC_0LE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C B E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14017_08 : ~halts (TM_from_str "1RB0LE_1LC0RC_0LG1RD_0RB0LA_0LF---_1RE1LB_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_0RG1LD_0LB0RA_0RF---_1LE1RB_1LD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14017_09 : ~halts (TM_from_str "1RB0LE_1LC0RC_0LG1RD_0RB1LA_0RE0LF_0LC---_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_0RG1LD_0LB1RA_0LE0RF_0RC---_1LF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14017_10 : ~halts (TM_from_str "1RB0LE_1LC0RC_0RD1LC_1RF1RA_0LC1LE_1RG0LF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C C A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14017_11 : ~halts (TM_from_str "1RB0LE_1LC0RC_0RE1RD_---1RE_1LF0RA_1RG0LF_1LG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14017_12 : ~halts (TM_from_str "1RB0LE_1LC0RC_0RG0LD_1RE0LA_0RF0LB_0LA1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14017_13 : ~halts (TM_from_str "1RB0LE_1LC0RC_0RG1LD_1RA1RB_---1LF_1RG1LD_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14017_14 : ~halts (TM_from_str "1RB0LE_1LC0RC_1LD1LA_1LE---_0LG0RF_1RC0RB_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LC_1RD1RA_1RE---_0RG0LF_1LC0LB_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.
