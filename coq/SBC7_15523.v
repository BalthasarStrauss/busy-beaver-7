(* SBC7_15523.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15523) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15523_00 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RD_0LA1RB_0LF1LE_0RG1LF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LD_0RA1LB_0RF1RE_0LG1RF_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15523_01 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RD_0LA1RB_0RE1LF_0LG---_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LD_0RA1LB_0LE1RF_0RG---_0RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15523_02 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RD_0LA1RB_0RF1LF_0LG---_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LD_0RA1LB_0LF1RF_0RG---_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15523_03 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RD_0LA1RB_0RF1LF_0LG0LD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LD_0RA1LB_0LF1RF_0RG0RD_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15523_04 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RD_0LA1RB_0RG1LF_0LF1LE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LD_0RA1LB_0LG1RF_0RF1RE_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15523_05 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RD_0LA1RB_0RG1LF_0LG---_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LD_0RA1LB_0LG1RF_0RG---_0RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15523_06 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RD_0LA1RB_1LE0LF_1RE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LD_0RA1LB_1RE0RF_1LE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15523_07 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RD_0LA1RE_0LF0LB_0LG0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LD_0RA1LE_0RF0RB_0RG0LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15523_08 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RD_0LA1RE_0LF0LB_0LG1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LD_0RA1LE_0RF0RB_0RG1RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15523_09 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RD_0LA1RE_1LB0LF_0RD0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LD_0RA1LE_1RB0RF_0LD0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15523_10 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RD_0LA1RE_1LB0LF_0RG0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LD_0RA1LE_1RB0RF_0LG0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15523_11 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RD_0LA1RE_1LB0LF_1LB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LD_0RA1LE_1RB0RF_1RB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15523_12 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RD_0LA1RE_1LB0LF_1RB0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LD_0RA1LE_1RB0RF_1LB0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=000011 d1=010011 d1a=01 *)
Lemma sbc7_15523_13 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RE_0LA0LF_1LE1RB_0LG---_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LE_0RA0RF_1RE1LB_0RG---_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [0;1] [1] [0;0;0;0;1;1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;1] [0;0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=000011 d1=010011 d1a=01 *)
Lemma sbc7_15523_14 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RE_0LA0LF_1LE1RB_0RG---_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LE_0RA0RF_1RE1LB_0LG---_0RG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [0;1] [1] [0;0;0;0;1;1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;1] [0;0;0;1;1] 15000%N. Qed.
