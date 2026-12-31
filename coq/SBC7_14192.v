(* SBC7_14192.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14192) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14192_00 : ~halts (TM_from_str "1RB0LF_1LB0LC_1LD0RF_0LE1LA_0RA0LG_1RE0RF_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14192_01 : ~halts (TM_from_str "1RB0LF_1LB0LC_1LD0RF_1LE1LF_1RD---_0RC1LG_1RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1RD0LF_1RE1RF_1LD---_0LC1RG_1LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14192_02 : ~halts (TM_from_str "1RB0LF_1LB0LC_1LD1LG_1LE1LD_1RA---_0LC0RE_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1RD1RG_1RE1RD_1LA---_0RC0LE_0RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14192_03 : ~halts (TM_from_str "1RB0LF_1LB0LC_1LD1LG_1LE1LE_1RA---_0LC0RE_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1RD1RG_1RE1RE_1LA---_0RC0LE_0RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14192_04 : ~halts (TM_from_str "1RB0LF_1LB0LC_1LD1LG_1LE1RA_0RD---_0LC0RD_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1RD1RG_1RE1LA_0LD---_0RC0LD_0RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14192_05 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD0LA_0RE0LF_0LA1RC_0RE0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14192_06 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD0LA_0RE0LG_0LA1RC_0RE---_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14192_07 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD0LA_0RE0RF_0LA1RC_0RE0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14192_08 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD0LA_0RE0RF_0LA1RC_0RE1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14192_09 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD0LA_0RE0RF_0LA1RC_0RE1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14192_10 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD0LA_0RE0RG_0LA1RC_0RE1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14192_11 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD0LA_0RE0RG_0LA1RC_0RE1RD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14192_12 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD0LA_0RE0RG_0LA1RC_0RE1RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14192_13 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD0LA_0RE0RG_0LA1RC_0RE1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14192_14 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD0LA_0RE1LF_0LA1RC_0RE0RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
