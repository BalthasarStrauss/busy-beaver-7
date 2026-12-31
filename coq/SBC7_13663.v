(* SBC7_13663.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13663) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13663_00 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LC0LA_0LE1RC_1LF0RD_0LG1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1RC0RA_0RE1LC_1RF0LD_0RG1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13663_01 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LC0LA_0LE1RC_1LF0RD_1RB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1RC0RA_0RE1LC_1RF0LD_1LB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13663_02 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LC0LA_0LE1RC_1LF0RG_0LG0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1RC0RA_0RE1LC_1RF0LG_0RG0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13663_03 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LC0LA_0LE1RC_1LF1LA_0LG1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1RC0RA_0RE1LC_1RF1RA_0RG1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13663_04 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LC0LA_0LE1RC_1LF1LA_0RE1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1RC0RA_0RE1LC_1RF1RA_0LE1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13663_05 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LC0LA_0LE1RC_1LF1LA_1RB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1RC0RA_0RE1LC_1RF1RA_1LB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13663_06 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LC0LA_0LE1RC_1LF1LF_1RB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1RC0RA_0RE1LC_1RF1RF_1LB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13663_07 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LC0LA_0LE1RC_1RD1LF_0LG0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1RC0RA_0RE1LC_1LD1RF_0RG0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13663_08 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LC0LA_0LE1RC_1RD1LF_0LG1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1RC0RA_0RE1LC_1LD1RF_0RG1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13663_09 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LC0LA_0LE1RC_1RD1LF_1RB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1RC0RA_0RE1LC_1LD1RF_1LB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13663_10 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LC0LA_1LE1RC_0LF---_1LA0RE_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1RC0RA_1RE1LC_0RF---_1RA0LE_0LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13663_11 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LC0LA_1LE1RC_0LF---_1LA1LA_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1RC0RA_1RE1LC_0RF---_1RA1RA_0LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13663_12 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LC0LA_1LE1RC_0LF---_1RE1LA_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1RC0RA_1RE1LC_0RF---_1LE1RA_0LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13663_13 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LC0LA_1LE1RC_0RF0LE_1LA1LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1RC0RA_1RE1LC_0LF0RE_1RA1RF_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13663_14 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LC0LA_1LE1RC_1LF---_1LA1LA_1RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LG_1RC0RA_1RE1LC_1RF---_1RA1RA_1LB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.
