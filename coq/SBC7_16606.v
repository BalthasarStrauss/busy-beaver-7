(* SBC7_16606.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16606) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16606_00 : ~halts (TM_from_str "1RB1RA_1LC1LE_0LE1LD_1LB1LF_0RE0RA_0LD0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_0RE1RD_1RB1RF_0LE0LA_0RD0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16606_01 : ~halts (TM_from_str "1RB1RA_1LC1LE_0RA1LD_1LE1LF_0LB0RA_0RB0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_0LA1RD_1RE1RF_0RB0LA_0LB0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16606_02 : ~halts (TM_from_str "1RB1RA_1LC1LE_0RC1LD_1RE1LF_0LB0RA_0RB0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_0LC1RD_1LE1RF_0RB0LA_0LB0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16606_03 : ~halts (TM_from_str "1RB1RA_1LC1LE_0RE1LD_1LE1LF_0LB0RA_0LD0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_0LE1RD_1RE1RF_0RB0LA_0RD0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16606_04 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LA1LD_1LE1LF_0LC0RA_0RB0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_1RA1RD_1RE1RF_0RC0LA_0LB0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16606_05 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LD0LB_1RC---_0RF0LF_1LB0RG_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_1RD0RB_1LC---_0LF0RF_1RB0LG_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16606_06 : ~halts (TM_from_str "1RB1RA_1LC1LE_1RA1LD_1LE1LF_0LB0RA_0LC0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_1LA1RD_1RE1RF_0RB0LA_0RC0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16606_07 : ~halts (TM_from_str "1RB1RA_1LC1LE_1RB1LD_1RE1LF_0LB0RA_0RB0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_1LB1RD_1LE1RF_0RB0LA_0LB0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16606_08 : ~halts (TM_from_str "1RB1RA_1LC1LF_0LG1LD_0RA1LE_0LB0LF_0RD0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RF_0RG1RD_0LA1RE_0RB0RF_0LD0LC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_16606_09 : ~halts (TM_from_str "1RB1RA_1LC1LF_1LE0LD_1LE0RB_1RD0LB_0RA0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RF_1RE0RD_1RE0LB_1LD0RB_0LA0RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16606_10 : ~halts (TM_from_str "1RB1RA_1LC1LF_1RA0LD_0LE0RD_1LF---_0RG0LG_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RF_1LA0RD_0RE0LD_1RF---_0LG0RG_1RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16606_11 : ~halts (TM_from_str "1RB1RA_1LC1LF_1RA0LD_0LE1LF_1LF---_0RG0LG_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RF_1LA0RD_0RE1RF_1RF---_0LG0RG_1RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16606_12 : ~halts (TM_from_str "1RB1RA_1LC1LF_1RA0LD_1LE1LF_1RC---_0RG0LG_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RF_1LA0RD_1RE1RF_1LC---_0LG0RG_1RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16606_13 : ~halts (TM_from_str "1RB1RA_1LC1LG_1RD0LC_0RE1RG_0LB1RF_0RG---_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16606_14 : ~halts (TM_from_str "1RB1RA_1LC1RB_0LE1RD_1LE0RB_---1LF_0LG0RE_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LB_0RE1LD_1RE0LB_---1RF_0RG0LE_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
