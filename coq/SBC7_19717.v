(* SBC7_19717.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19717) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19717_00 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD1RG_1LA1RF_0LD0LD_0RG---_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19717_01 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD1RG_1LA1RF_0LD0LE_0LC---_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19717_02 : ~halts (TM_from_str "1RB1LE_0RC0RC_0LD1RF_0LA0RG_1LD1RF_0RE1LB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_0RD1LF_0RA0LG_1RD1LF_0LE1RB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19717_03 : ~halts (TM_from_str "1RB1LE_0RC0RC_0RD1RG_1LE1RF_0LF0RB_1RC0LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19717_04 : ~halts (TM_from_str "1RB1LE_0RC0RC_1LD0RF_0LA0RF_0LB0LG_0RD1RA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F C [0] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19717_05 : ~halts (TM_from_str "1RB1LE_0RC0RC_1LD0RF_0LA0RF_0LB1RG_0RD1RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F C [0] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_19717_06 : ~halts (TM_from_str "1RB1LE_0RC0RC_1LD0RF_0LA1RA_0LB1RG_1RC1RA_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F C [0] [0] [1;0;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_19717_07 : ~halts (TM_from_str "1RB1LE_0RC0RC_1LD0RF_0LA1RB_0LB1RG_1RC1RA_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_19717_08 : ~halts (TM_from_str "1RB1LE_0RC0RC_1LD0RF_0LA1RD_0LB1RG_1RC1RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_19717_09 : ~halts (TM_from_str "1RB1LE_0RC0RC_1LD0RF_0LA1RD_0LB1RG_1RC1RA_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F C [0] [0] [1;0;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19717_10 : ~halts (TM_from_str "1RB1LE_0RC0RC_1LD0RF_0LA1RG_0LB1RB_0RD1RA_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [1] [0;1;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_19717_11 : ~halts (TM_from_str "1RB1LE_0RC0RC_1LD0RF_0LA1RG_0LB1RG_1RC1RA_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F C [0] [0] [1;0;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19717_12 : ~halts (TM_from_str "1RB1LE_0RC0RC_1LD1RA_1LE0LC_1LF0LA_0RC0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_1RD1LA_1RE0RC_1RF0RA_0LC0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C E F [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19717_13 : ~halts (TM_from_str "1RB1LE_0RC0RC_1LD1RA_1LE0LC_1LF0LA_1RB0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_1RD1LA_1RE0RC_1RF0RA_1LB0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C E F [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19717_14 : ~halts (TM_from_str "1RB1LE_0RC0RC_1LD1RA_1LE0LD_0LA0LF_0RB1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LC_1RD1LA_1RE0RD_0RA0RF_0LB1RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.
