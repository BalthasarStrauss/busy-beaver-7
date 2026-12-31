(* SBC7_14195.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14195) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14195_00 : ~halts (TM_from_str "1RB0LF_1LB0RC_1RE0LD_1LA---_1LC0LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0LC_1LE0RD_1RA---_1RC0RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14195_01 : ~halts (TM_from_str "1RB0LF_1LB0RC_1RE0LD_1LA0RC_1RD0RG_1RB0LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14195_02 : ~halts (TM_from_str "1RB0LF_1LB0RC_1RE0LD_1LA0RC_1RD0RG_1RB0LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14195_03 : ~halts (TM_from_str "1RB0LF_1LB0RC_1RE0LD_1LA0RC_1RD0RG_1RB0LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14195_04 : ~halts (TM_from_str "1RB0LF_1LB1LC_1LA1RD_0LE1RD_---0RA_1LG1LE_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1RC_1RA1LD_0RE1LD_---0LA_1RG1RE_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14195_05 : ~halts (TM_from_str "1RB0LF_1LB1LC_1LD---_0RE0LF_0RA0RF_1RE0LG_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1RC_1RD---_0LE0RF_0LA0LF_1LE0RG_1RF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14195_06 : ~halts (TM_from_str "1RB0LF_1LB1LC_1LD---_1RE0LF_0RA0RD_1RE0LG_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1RC_1RD---_1LE0RF_0LA0LD_1LE0RG_1RF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_14195_07 : ~halts (TM_from_str "1RB0LF_1LB1LC_1LD0LE_1LA0RG_1RF1LD_0RD---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1RC_1RD0RE_1RA0LG_1LF1RD_0LD---_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F D [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14195_08 : ~halts (TM_from_str "1RB0LF_1LB1LC_1LD0LG_1LE0RE_0RA0LC_1RF0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1RC_1RD0RG_1RE0LE_0LA0RC_1LF0RD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14195_09 : ~halts (TM_from_str "1RB0LF_1LB1LC_1LD0RA_1LE1RA_0RA0LC_1RG0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1RC_1RD0LA_1RE1LA_0LA0RC_1LG0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14195_10 : ~halts (TM_from_str "1RB0LF_1LB1LC_1LD0RA_1LE1RA_1RB0LC_1RG0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1RC_1RD0LA_1RE1LA_1LB0RC_1LG0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14195_11 : ~halts (TM_from_str "1RB0LF_1LB1LC_1LD1LF_1LE0RE_0RA0LC_1RG---_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1RC_1RD1RF_1RE0LE_0LA0RC_1LG---_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14195_12 : ~halts (TM_from_str "1RB0LF_1LB1LC_1LD1LF_1LE0RE_0RA0LC_1RG---_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1RC_1RD1RF_1RE0LE_0LA0RC_1LG---_1LG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14195_13 : ~halts (TM_from_str "1RB0LF_1LB1LC_1LD1LG_1LE0RE_0RA0LC_1RF0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1RC_1RD1RG_1RE0LE_0LA0RC_1LF0RD_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14195_14 : ~halts (TM_from_str "1RB0LF_1LB1LC_1LD1LG_1LE0RE_0RA0LC_1RG0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1RC_1RD1RG_1RE0LE_0LA0RC_1LG0RD_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
