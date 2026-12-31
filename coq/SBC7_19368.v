(* SBC7_19368.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19368) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19368_00 : ~halts (TM_from_str "1RB1LB_0RC0RF_1RD0LE_1LA1RA_1LC1RE_1RB0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19368_01 : ~halts (TM_from_str "1RB1LB_0RC0RF_1RD0LE_1LA1RF_1LC1RE_1RB0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19368_02 : ~halts (TM_from_str "1RB1LB_0RC0RG_0LD---_1LE0LD_1RB0LF_1RA1LG_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LG_0RD---_1RE0RD_1LB0RF_1LA1RG_1RD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D G [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19368_03 : ~halts (TM_from_str "1RB1LB_0RC0RG_0LD---_1LE0LD_1RB0LF_1RE1LG_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LG_0RD---_1RE0RD_1LB0RF_1LE1RG_1RD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D G [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19368_04 : ~halts (TM_from_str "1RB1LB_0RC0RG_1LD---_1LE0LD_1RB0LF_1RA1LG_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LG_1RD---_1RE0RD_1LB0RF_1LA1RG_1RD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E D [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19368_05 : ~halts (TM_from_str "1RB1LB_0RC0RG_1LD---_1LE0LD_1RB0LF_1RE1LG_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LG_1RD---_1RE0RD_1LB0RF_1LE1RG_1RD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E D [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19368_06 : ~halts (TM_from_str "1RB1LB_0RC0RG_1LD1LE_0LE---_0RF1LE_0LA1RA_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19368_07 : ~halts (TM_from_str "1RB1LB_0RC0RG_1LD1RA_0LE---_0RF1LE_0LA1LB_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19368_08 : ~halts (TM_from_str "1RB1LB_0RC0RG_1LD1RA_0LE---_0RF1LE_0LA1RA_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19368_09 : ~halts (TM_from_str "1RB1LB_0RC0RG_1LD1RA_0LE---_1RB1LF_0RA1LB_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19368_10 : ~halts (TM_from_str "1RB1LB_0RC0RG_1LD1RA_0LE---_1RF1LF_0RF1LB_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19368_11 : ~halts (TM_from_str "1RB1LB_0RC0RG_1LD1RA_0LE---_1RG1LF_0RF1LB_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19368_12 : ~halts (TM_from_str "1RB1LB_0RC0RG_1LD1RA_0LE0LD_1RB0LF_1LB1LC_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LG_1RD1LA_0RE0RD_1LB0RF_1RB1RC_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19368_13 : ~halts (TM_from_str "1RB1LB_0RC0RG_1LD1RA_0LE0LD_1RB0LF_1RA1LC_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LG_1RD1LA_0RE0RD_1LB0RF_1LA1RC_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19368_14 : ~halts (TM_from_str "1RB1LB_0RC0RG_1LD1RA_0LE0LD_1RB0LF_1RE1LC_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LG_1RD1LA_0RE0RD_1LB0RF_1LE1RC_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.
