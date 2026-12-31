(* SBC7_19447.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19447) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19447_00 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RE_0LA1RF_0LA0RE_---1LB_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LE_0RA1LF_0RA0LE_---1RB_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19447_01 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RE_0LA1RF_0LA0RE_0LB0LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LE_0RA1LF_0RA0LE_0RB0RD_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19447_02 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RE_0LA1RF_0LA0RE_0LD0LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LE_0RA1LF_0RA0LE_0RD0RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19447_03 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RE_0LA1RF_0LF0RD_0RD0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LE_0RA1LF_0RF0LD_0LD0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19447_04 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RE_0LA1RF_0LF0RD_0RG0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LE_0RA1LF_0RF0LD_0LG0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19447_05 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RE_0LA1RF_0LF0RD_1RB0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LE_0RA1LF_0RF0LD_1LB0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19447_06 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RE_0LA1RF_0RF0RD_0LD0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LE_0RA1LF_0LF0LD_0RD0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19447_07 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RE_0LA1RF_0RF0RD_0LD0LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LE_0RA1LF_0LF0LD_0RD0RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19447_08 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RE_0LA1RF_0RF0RD_0LG0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LE_0RA1LF_0LF0LD_0RG0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19447_09 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RE_0LA1RG_0LA0LF_0RA---_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LE_0RA1LG_0RA0RF_0LA---_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19447_10 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RE_0LA1RG_1LA0LF_0RA0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LE_0RA1LG_1RA0RF_0LA0RD_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_19447_11 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RF_0LE1LF_1LB1LF_0LA1RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LF_0RE1RF_1RB1RF_0RA1LB_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C F [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_19447_12 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RF_0LE1RB_1LF1LF_0LA1LB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LF_0RE1LB_1RF1RF_0RA1RB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F C [0] [1] [0;1;0;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19447_13 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RF_0LE1RD_1LB1LF_0LA1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LF_0RE1LD_1RB1RF_0RA1LB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19447_14 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RF_0LE1RD_1LB1LF_0LA1RB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LF_0RE1LD_1RB1RF_0RA1LB_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.
