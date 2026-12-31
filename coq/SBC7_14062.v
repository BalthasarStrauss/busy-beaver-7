(* SBC7_14062.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14062) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14062_00 : ~halts (TM_from_str "1RB0LE_1RC0LC_1LD0RA_1RF0LA_0RD1RC_0LB1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14062_01 : ~halts (TM_from_str "1RB0LE_1RC0LC_1LD0RA_1RF0LA_0RF0RG_1RG1RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14062_02 : ~halts (TM_from_str "1RB0LE_1RC0LC_1LD0RA_1RF0LA_0RF1RC_1RG1RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14062_03 : ~halts (TM_from_str "1RB0LE_1RC0LC_1LD1LF_0LF1LE_1RG1RB_0LA0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RC_1RD1RF_0RF1RE_1LG1LB_0RA0LF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14062_04 : ~halts (TM_from_str "1RB0LE_1RC0LC_1LD1LF_1LG1LE_0LC1RB_0LA0RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RC_1RD1RF_1RG1RE_0RC1LB_0RA0LF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14062_05 : ~halts (TM_from_str "1RB0LE_1RC0LC_1LD1LG_0LB1LE_1RD0LF_0RA---_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RC_1RD1RG_0RB1RE_1LD0RF_0LA---_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat G E G [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14062_06 : ~halts (TM_from_str "1RB0LE_1RC0LC_1LD1LG_0LG1LE_0LC0LF_0RA---_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RC_1RD1RG_0RG1RE_0RC0RF_0LA---_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14062_07 : ~halts (TM_from_str "1RB0LE_1RC0LC_1LD1RG_0LD0RA_1LF1RD_1LA0LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RC_1RD1LG_0RD0LA_1RF1LD_1RA0RF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_14062_08 : ~halts (TM_from_str "1RB0LE_1RC0LC_1RD0RA_1LA0LC_1LG0LF_---1LE_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RC_1LD0LA_1RA0RC_1RG0RF_---1RE_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;0;1] [0] [0;1;1;0;0;1] [0;1;0;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_14062_09 : ~halts (TM_from_str "1RB0LE_1RC0LD_0LB1LE_1RA1LC_0RG0LF_---1RE_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [0] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14062_10 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LB1RE_---1RE_0LF1LB_0RC1LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RD_1RB1LE_---1LE_0RF1RB_0LC1RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14062_11 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LD1LF_0LG1RE_0LC1LB_0LA0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RD_1RD1RF_0RG1LE_0RC1RB_0RA0LF_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14062_12 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LD1LG_1LA0LA_1LF1LF_0LB---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RD_1RD1RG_1RA0RA_1RF1RF_0RB---_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A B [1] [0] [1;0;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_14062_13 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LD1LG_1LG0LA_1LF1LB_0LB---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RD_1RD1RG_1RG0RA_1RF1RB_0RB---_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_14062_14 : ~halts (TM_from_str "1RB0LE_1RC0LD_1RD0LE_1RE1RB_1LF1RG_0LC1LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [1] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.
