(* SBC7_19132.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19132) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_19132_00 : ~halts (TM_from_str "1RB0RF_1LC1LD_1LG1LD_1RE0LB_0LD1LA_---0RG_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RD_1RG1RD_1LE0RB_0RD1RA_---0LG_1LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C B [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19132_01 : ~halts (TM_from_str "1RB0RF_1LC1LD_1RD0LB_0LA0RE_1RA1RF_0RD1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19132_02 : ~halts (TM_from_str "1RB0RF_1LC1LD_1RD0LB_0LG0RE_1RA1RF_0RD0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=110011 d1=010011 d1a=- *)
Lemma sbc7_19132_03 : ~halts (TM_from_str "1RB0RF_1LC1LE_0LA1LD_0LE0LA_0LF0LC_1RG0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_0RA1RD_0RE0RA_0RF0RC_1LG0LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A C [0] [0] [0;0;1] [0] [1;1;0;0;1;1] [0;1;0;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110101 d1=110111 d1a=11 *)
Lemma sbc7_19132_04 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LF0LD_1RA---_0LB1LB_0RG0RG_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_1RF0RD_1LA---_0RB1RB_0LG0LG_1LB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E B [0] [1] [0;1;0] [1] [1;1;0;1;0;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19132_05 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LG0LD_0RA0RB_0LF1LD_0LB1RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_1RG0RD_0LA0LB_0RF1RD_0RB1LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19132_06 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RE0LD_1LC1RB_1RG1RA_1RB0RE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19132_07 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RE0LD_1LC1RD_1RG1RA_1RB0RE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19132_08 : ~halts (TM_from_str "1RB0RF_1LC1LF_0LD1RD_0LA1LE_0LG1LF_1RG---_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RF_0RD1LD_0RA1RE_0RG1RF_1LG---_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_19132_09 : ~halts (TM_from_str "1RB0RF_1LC1LF_0LE1LD_0LB---_0RA1LF_0LG0LG_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RF_0RE1RD_0RB---_0LA1RF_0RG0RG_1LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_19132_10 : ~halts (TM_from_str "1RB0RF_1LC1LF_0LE1LD_0LB---_0RA1RD_0LG0LG_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RF_0RE1RD_0RB---_0LA1LD_0RG0RG_1LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19132_11 : ~halts (TM_from_str "1RB0RF_1LC1LF_0LE1LD_1LB---_0RA1RD_0LG0LG_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RF_0RE1RD_1RB---_0LA1LD_0RG0RG_1LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F C [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19132_12 : ~halts (TM_from_str "1RB0RF_1LC1LF_1LD0LD_1LE1RE_1LA0LC_1RG0RB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RF_1RD0RD_1RE1LE_1RA0RC_1LG0LB_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19132_13 : ~halts (TM_from_str "1RB0RF_1LC1LF_1LD1RC_1RE0LC_---1RA_1LG1RG_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_19132_14 : ~halts (TM_from_str "1RB0RF_1LC1LF_1LE1LD_0LE---_0RA1LF_0LG0LG_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RF_1RE1RD_0RE---_0LA1RF_0RG0RG_1LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F C [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.
