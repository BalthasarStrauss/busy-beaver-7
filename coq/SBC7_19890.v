(* SBC7_19890.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19890) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_19890_00 : ~halts (TM_from_str "1RB1LF_1LC0RE_---1LD_1LE1LG_1RB1LA_1RA0LD_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_---1RD_1RE1RG_1LB1RA_1LA0RD_1RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E E F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19890_01 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LA1LD_1LA1LG_0RC1RB_0LC0RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RA1RD_1RA1RG_0LC1LB_0RC0LC_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19890_02 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LA1RD_0RB0LE_0LA1RD_0LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RA1LD_0LB0RE_0RA1LD_0RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19890_03 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LB0LD_1LA---_0LF0RC_0RG0LD_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RB0RD_1RA---_0RF0LC_0LG0RD_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19890_04 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LB0LD_1LA---_0LF1LC_0RG0LD_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RB0RD_1RA---_0RF1RC_0LG0RD_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19890_05 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LB0LD_1LA0LF_1RB0RC_1RC0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RB0RD_1RA0RF_1LB0LC_1LC0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19890_06 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LB0LD_1LA0LF_1RB0RC_1RC1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RB0RD_1RA0RF_1LB0LC_1LC1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19890_07 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LB0LD_1LA0LF_1RB0RG_1RC0LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RB0RD_1RA0RF_1LB0LG_1LC0RD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19890_08 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LB0LD_1LA0LF_1RB1LC_1RC0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RB0RD_1RA0RF_1LB1RC_1LC0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19890_09 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LB0LD_1LA0LF_1RB1LC_1RC1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RB0RD_1RA0RF_1LB1RC_1LC1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19890_10 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LD0LC_1LA1LC_0RF1RC_0LG0RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RD0RC_1RA1RC_0LF1LC_0RG0LA_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A E [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19890_11 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LE0LD_1LA0RC_1RB0LG_0LC0RF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RE0RD_1RA0LC_1LB0RG_0RC0LF_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19890_12 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LE0LD_1LA0RC_1RB1LG_0LC0RF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RE0RD_1RA0LC_1LB1RG_0RC0LF_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19890_13 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LE0LD_1LA1RB_1RB0LG_0LC0RF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RE0RD_1RA1LB_1LB0RG_0RC0LF_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19890_14 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LE0LD_1LA1RB_1RB1LG_0LC0RF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RE0RD_1RA1LB_1LB1RG_0RC0LF_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
