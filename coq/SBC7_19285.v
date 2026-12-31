(* SBC7_19285.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19285) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19285_00 : ~halts (TM_from_str "1RB1LA_0LA0LC_0LG0RD_1RE1LF_0RF---_1LG1RB_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0RC_0RG0LD_1LE1RF_0LF---_1RG1LB_0RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19285_01 : ~halts (TM_from_str "1RB1LA_0LA0LC_1RD1LC_1RE1LB_0RA1RF_0RE0RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19285_02 : ~halts (TM_from_str "1RB1LA_0LA0RC_0RD0RG_1LE1RF_0LF0RB_1RC0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19285_03 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0LG_1LE0LG_1LF1LE_0RA0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0RG_1RE0RG_1RF1RE_0LA0RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19285_04 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_1LE0LF_1LG0LF_0RD---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_1RE0RF_1RG0RF_0LD---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19285_05 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_1LE0LF_1LG1LF_0RD---_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_1RE0RF_1RG1RF_0LD---_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19285_06 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_1LE0LF_1LG1LF_0RD---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_1RE0RF_1RG1RF_0LD---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19285_07 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_1LE0LG_1LF1LE_1RB0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_1RE0RG_1RF1RE_1LB0RD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19285_08 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_1LE0LG_1LF1LE_1RB0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_1RE0RG_1RF1RE_1LB0RD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19285_09 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_1LE0LG_1LF1LE_1RB0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_1RE0RG_1RF1RE_1LB0RD_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19285_10 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_1LE1LF_1LG1LF_1LG---_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_1RE1RF_1RG1RF_1RG---_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19285_11 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_1LE1LF_1LG1LF_1LG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_1RE1RF_1RG1RF_1RG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19285_12 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_1LE1LG_1LF1LE_0RA0LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_1RE1RG_1RF1RE_0LA0RD_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19285_13 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_1LE1LG_1LF1LE_0RA0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_1RE1RG_1RF1RE_0LA0RD_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19285_14 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_1LE1LG_1LF1LE_0RA0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_1RE1RG_1RF1RE_0LA0RD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.
