(* SBC7_19884.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19884) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19884_00 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_0LC0LG_1LA1RE_0LA0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_0RC0RG_1RA1LE_0RA0RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [1] [0] [0] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19884_01 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_0LC0LG_1LA1RE_0LA0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_0RC0RG_1RA1LE_0RA0LA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19884_02 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_0LC0LG_1LA1RE_0LA0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_0RC0RG_1RA1LE_0RA0LA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19884_03 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_0LC0LG_1LA1RE_1LC0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_0RC0RG_1RA1LE_1RC0RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19884_04 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_0LC0LG_1LA1RE_1LC0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_0RC0RG_1RA1LE_1RC0RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19884_05 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_0LC0LG_1LA1RE_1RA0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_0RC0RG_1RA1LE_1LA0RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19884_06 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_0LC0LG_1LA1RE_1RA0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_0RC0RG_1RA1LE_1LA0RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19884_07 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_0LC0LG_1LA1RE_1RE0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_0RC0RG_1RA1LE_1LE0RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19884_08 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_0LC0LG_1LA1RE_1RE0LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_0RC0RG_1RA1LE_1LE0RA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19884_09 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_0LC1LA_1LA1RE_0LG0LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_0RC1RA_1RA1LE_0RG0RA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19884_10 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_0LC1LA_1LA1RE_1LG0LA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_0RC1RA_1RA1LE_1RG0RA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19884_11 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_0LC1LA_1LA1RE_1LG0LA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_0RC1RA_1RA1LE_1RG0RA_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19884_12 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_0LC1LA_1LA1RE_1LG0LA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_0RC1RA_1RA1LE_1RG0RA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19884_13 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_0LC1LG_1LA1RE_0LA0LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_0RC1RG_1RA1LE_0RA0RA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19884_14 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_0LC1LG_1LA1RE_0LA0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_0RC1RG_1RA1LE_0RA0LA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
