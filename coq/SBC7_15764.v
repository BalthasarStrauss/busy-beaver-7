(* SBC7_15764.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15764) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15764_00 : ~halts (TM_from_str "1RB1LD_1LB1LC_1LD0RA_1RC0LE_1LG0LF_---1LG_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1RC_1RD0LA_1LC0RE_1RG0RF_---1RG_0RC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15764_01 : ~halts (TM_from_str "1RB1LD_1LB1LC_1LD0RA_1RC0LE_1LG1LF_---0RD_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1RC_1RD0LA_1LC0RE_1RG1RF_---0LD_0RC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15764_02 : ~halts (TM_from_str "1RB1LD_1LB1LC_1LD0RA_1RC0LE_1LG1LF_---0RG_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1RC_1RD0LA_1LC0RE_1RG1RF_---0LG_0RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15764_03 : ~halts (TM_from_str "1RB1LD_1LB1LC_1LD0RA_1RC1LE_0LG0LF_0RE0LA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1RC_1RD0LA_1LC1RE_0RG0RF_0LE0RA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15764_04 : ~halts (TM_from_str "1RB1LD_1LB1LC_1LD0RA_1RC1LE_0LG0LF_1LD0LA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1RC_1RD0LA_1LC1RE_0RG0RF_1RD0RA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15764_05 : ~halts (TM_from_str "1RB1LD_1LB1LC_1LD0RA_1RC1LE_0LG0LF_1LD0LA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1RC_1RD0LA_1LC1RE_0RG0RF_1RD0RA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15764_06 : ~halts (TM_from_str "1RB1LD_1LB1LC_1LD0RA_1RC1LE_1LG0LF_0RE0LA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1RC_1RD0LA_1LC1RE_1RG0RF_0LE0RA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15764_07 : ~halts (TM_from_str "1RB1LD_1LB1LC_1LD0RA_1RC1LE_1LG0LF_1LD0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1RC_1RD0LA_1LC1RE_1RG0RF_1RD0RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15764_08 : ~halts (TM_from_str "1RB1LD_1LB1LC_1LD0RA_1RC1LE_1LG0LF_1LD0LA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1RC_1RD0LA_1LC1RE_1RG0RF_1RD0RA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15764_09 : ~halts (TM_from_str "1RB1LD_1LB1LC_1LD0RA_1RC1RE_---1LF_0LC0LG_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1RC_1RD0LA_1LC1LE_---1RF_0RC0RG_1RF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15764_10 : ~halts (TM_from_str "1RB1LD_1LB1LC_1LD0RG_1RE0LF_---0RA_1LG0LC_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1RC_1RD0LG_1LE0RF_---0LA_1RG0RC_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15764_11 : ~halts (TM_from_str "1RB1LD_1LB1LC_1LD1RE_1RB1LF_---0RA_0LC0LG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1RC_1RD1LE_1LB1RF_---0LA_0RC0RG_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15764_12 : ~halts (TM_from_str "1RB1LD_1LB1LC_1LD1RE_1RB1LF_---0RA_0LC0LG_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1RC_1RD1LE_1LB1RF_---0LA_0RC0RG_1RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15764_13 : ~halts (TM_from_str "1RB1LD_1LB1LC_1LD1RE_1RE1LF_---0RA_0LC0LG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1RC_1RD1LE_1LE1RF_---0LA_0RC0RG_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15764_14 : ~halts (TM_from_str "1RB1LD_1LB1LC_1RA0LD_0RF1LE_0LF0LC_0RA0LG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RB1RC_1LA0RD_0LF1RE_0RF0RC_0LA0RG_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
