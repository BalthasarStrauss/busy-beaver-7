(* SBC7_17472.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17472) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17472_00 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RF_0LE1LB_1RG1LF_0LA1LG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LF_0RE1RB_1LG1RF_0RA1RG_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17472_01 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RF_0LE1RB_1RA1LF_0LA1LG_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LF_0RE1LB_1LA1RF_0RA1RG_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17472_02 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RF_0LE1RD_1RA1LF_0LA1LG_0RG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LF_0RE1LD_1LA1RF_0RA1RG_0LG1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17472_03 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RG_0LE0RF_0RA1LF_0LA1LB_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LG_0RE0LF_0LA1RF_0RA1RB_0RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17472_04 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RG_0LE0RF_1RA1LF_0LA1LB_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LG_0RE0LF_1LA1RF_0RA1RB_1RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17472_05 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RG_0LE0RF_1RC1LF_0LA1LB_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LG_0RE0LF_1LC1RF_0RA1RB_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17472_06 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RG_0LE0RF_1RC1LF_0LA1LB_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LG_0RE0LF_1LC1RF_0RA1RB_0RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17472_07 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RG_0LE1LB_0RA1LF_0LA0RC_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LG_0RE1RB_0LA1RF_0RA0LC_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17472_08 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RG_0LE1LB_0RA1LF_0LA0RF_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LG_0RE1RB_0LA1RF_0RA0LF_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17472_09 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RG_0LE1RB_0RA1LF_0LA1LB_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LG_0RE1LB_0LA1RF_0RA1RB_0RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17472_10 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RG_0LE1RB_0RA1LF_0LA1LG_0LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LG_0RE1LB_0LA1RF_0RA1RG_0RD1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_17472_11 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1RA_0LE0RF_0RG0LF_1RE1LC_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD1LA_0RE0LF_0LG0RF_1LE1RC_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [1] [1] [0;1;1] [1] [1;1;1;0;0;1] [1;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17472_12 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1RG_0LE1RB_1RA1LF_0LA1LE_0LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD1LG_0RE1LB_1LA1RF_0RA1RE_0RD1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17472_13 : ~halts (TM_from_str "1RB0LD_0RC0LC_1LD0RF_0LE0RC_0RA1LF_0LA1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RC_1RD0LF_0RE0LC_0LA1RF_0RA1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17472_14 : ~halts (TM_from_str "1RB0LD_0RC0LC_1LD0RF_0LE0RF_1RA1LF_0LA1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RC_1RD0LF_0RE0LF_1LA1RF_0RA1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
