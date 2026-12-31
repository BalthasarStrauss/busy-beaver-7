(* SBC7_19764.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19764) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19764_00 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RA0LD_1LE0RG_1LF0LG_1LG1RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_0LA0RD_1RE0LG_1RF0RG_1RG1LC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19764_01 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RA0LD_1LE1LC_1RB0LF_0LC0LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_0LA0RD_1RE1RC_1LB0RF_0RC0RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19764_02 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RA0LD_1LE1LC_1RB0LF_0LC0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_0LA0RD_1RE1RC_1LB0RF_0RC0RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19764_03 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RA1LD_1RE1LG_0LD0LF_0LC1LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_0LA1RD_1LE1RG_0RD0RF_0RC1RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19764_04 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RB1LD_1RA---_1RB1LF_0LB0LG_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_0LB1RD_1LA---_1LB1RF_0RB0RG_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19764_05 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RD1LD_1LA1LF_1RB1RD_---0LG_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_0LD1RD_1RA1RF_1LB1LD_---0RG_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G D [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19764_06 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RD1LD_1LA1LG_0RF0LF_1LA0LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_0LD1RD_1RA1RG_0LF0RF_1RA0RC_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19764_07 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RD1LD_1LA1LG_0RF0LF_1LA0LC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_0LD1RD_1RA1RG_0LF0RF_1RA0RC_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19764_08 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RD1LD_1LA1LG_0RF1RD_1LA0LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_0LD1RD_1RA1RG_0LF1LD_1RA0RC_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19764_09 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RD1LD_1LA1LG_1RB0LF_1LA0LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_0LD1RD_1RA1RG_1LB0RF_1RA0RC_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19764_10 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RD1LD_1LA1LG_1RB0LF_1LA0LC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_0LD1RD_1RA1RG_1LB0RF_1RA0RC_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19764_11 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RF0LD_1LE0LF_1RB1LC_0RD0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_0LF0RD_1RE0RF_1LB1RC_0LD0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19764_12 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RF1LD_1LA1LG_0RF0LF_1LA0LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_0LF1RD_1RA1RG_0LF0RF_1RA0RC_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19764_13 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RF1LD_1LA1LG_0RF1RD_1LA0LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_0LF1RD_1RA1RG_0LF1LD_1RA0RC_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19764_14 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RF1LD_1LA1LG_1RB0LF_1LA0LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LA_0LF1RD_1RA1RG_1LB0RF_1RA0RC_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.
