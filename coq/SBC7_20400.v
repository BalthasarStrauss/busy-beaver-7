(* SBC7_20400.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20400) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20400_00 : ~halts (TM_from_str "1RB1RG_1LC1LE_0LD1RD_---0LB_1LF0LD_1RA0RB_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20400_01 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RA1RD_0LD1LB_0LC1LF_1RG---_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RE_0LA1LD_0RD1RB_0RC1RF_1LG---_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20400_02 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RA1RD_0RA1LB_0LD0LF_1RC---_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RE_0LA1LD_0LA1RB_0RD0RF_1LC---_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_20400_03 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RA1RD_0RA1LB_0LD0LF_1RD---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RE_0LA1LD_0LA1RB_0RD0RF_1LD---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20400_04 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RA1RD_0RA1LB_0LD0LF_1RD---_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RE_0LA1LD_0LA1RB_0RD0RF_1LD---_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20400_05 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RA1RD_0RA1LB_0LD1LF_1RG---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RE_0LA1LD_0LA1RB_0RD1RF_1LG---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20400_06 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RA1RD_0RA1LB_0LD1LF_1RG---_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RE_0LA1LD_0LA1RB_0RD1RF_1LG---_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20400_07 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RA1RD_0RF1LB_0LD0LF_1RC---_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RE_0LA1LD_0LF1RB_0RD0RF_1LC---_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20400_08 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RC1RD_1RF1LB_0LD0LC_1LA---_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RE_0LC1LD_1LF1RB_0RD0RC_1RA---_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20400_09 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RG1RD_0RA1LB_0LD0LF_1RD---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RE_0LG1LD_0LA1RB_0RD0RF_1LD---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20400_10 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RG1RD_0RA1LB_0LD1LF_1RG---_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RE_0LG1LD_0LA1RB_0RD1RF_1LG---_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_20400_11 : ~halts (TM_from_str "1RB1RG_1LC1LE_1LD0LC_1LA0LA_0LG1LF_0RA---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RE_1RD0RC_1RA0RA_0RG1RF_0LA---_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_20400_12 : ~halts (TM_from_str "1RB1RG_1LC1LE_1LD0LC_1LA0LA_1LG0LF_1RE---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RE_1RD0RC_1RA0RA_1RG0RF_1LE---_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_20400_13 : ~halts (TM_from_str "1RB1RG_1LC1LE_1LD0LC_1LA0LA_1LG1LF_0RA---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RE_1RD0RC_1RA0RA_1RG1RF_0LA---_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20400_14 : ~halts (TM_from_str "1RB1RG_1LC1LE_1RB1RD_---0LB_1LF0LD_1RA0RB_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
