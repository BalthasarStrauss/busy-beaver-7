(* SBC7_19568.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19568) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_19568_00 : ~halts (TM_from_str "1RB1LD_0RC0RA_1RD1RG_0LE0LB_0LA0LF_1LA---_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LA_1LD1LG_0RE0RB_0RA0RF_1RA---_0LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_19568_01 : ~halts (TM_from_str "1RB1LD_0RC0RA_1RD1RG_0LE0LB_0LA0LF_1LA---_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LA_1LD1LG_0RE0RB_0RA0RF_1RA---_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19568_02 : ~halts (TM_from_str "1RB1LD_0RC0RB_0LD0RA_1RE---_1LF0LG_1RC0LE_0LD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19568_03 : ~halts (TM_from_str "1RB1LD_0RC0RB_0RD0RF_1LE0RG_0LA0LA_1LD1RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19568_04 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RB_0LE---_1RB1LF_1RE0LG_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD1LB_0RE---_1LB1RF_1LE0RG_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19568_05 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RB_0LE0LE_1LA1LF_0LG---_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD1LB_0RE0RE_1RA1RF_0RG---_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19568_06 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RB_0LE0LE_1LA1LF_0LG---_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD1LB_0RE0RE_1RA1RF_0RG---_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19568_07 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RB_0LE0LE_1LA1LF_0LG---_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD1LB_0RE0RE_1RA1RF_0RG---_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19568_08 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RB_0LE0LE_1LA1LF_0LG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD1LB_0RE0RE_1RA1RF_0RG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19568_09 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RB_0LE0RA_1LA1LF_0LG---_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD1LB_0RE0LA_1RA1RF_0RG---_0RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19568_10 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RB_0LE0RA_1LA1LF_0LG---_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD1LB_0RE0LA_1RA1RF_0RG---_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19568_11 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RB_0LE0RA_1LA1LF_0LG---_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD1LB_0RE0LA_1RA1RF_0RG---_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19568_12 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RE_0LA0LE_1RF0LG_1RC1LB_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19568_13 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RE_0LA0LG_1RF0LA_1RC1LB_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19568_14 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RE_0LA0RG_1RF1RD_0RC1LB_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
