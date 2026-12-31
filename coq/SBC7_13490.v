(* SBC7_13490.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13490) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13490_00 : ~halts (TM_from_str "1RB0LC_1LA1LE_1RD1LF_1RB0LE_0LC0RE_0LD1LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_1LD1RF_1LB0RE_0RC0LE_0RD1RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13490_01 : ~halts (TM_from_str "1RB0LC_1LA1LE_1RD1LF_1RB0LG_0LC0RE_0LD0LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_1LD1RF_1LB0RG_0RC0LE_0RD0RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13490_02 : ~halts (TM_from_str "1RB0LC_1LA1LE_1RD1LF_1RB0LG_0LC0RE_0LD1LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_1LD1RF_1LB0RG_0RC0LE_0RD1RE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13490_03 : ~halts (TM_from_str "1RB0LC_1LA1LE_1RD1LF_1RB0LG_0LC0RE_0LD1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_1LD1RF_1LB0RG_0RC0LE_0RD1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13490_04 : ~halts (TM_from_str "1RB0LC_1LA1LE_1RD1LF_1RB0LG_0LC0RE_0LD1RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_1LD1RF_1LB0RG_0RC0LE_0RD1LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13490_05 : ~halts (TM_from_str "1RB0LC_1LA1LE_1RD1LF_1RB1LG_0LC0RE_0LD0LA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_1LD1RF_1LB1RG_0RC0LE_0RD0RA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13490_06 : ~halts (TM_from_str "1RB0LC_1LA1LE_1RD1LF_1RE1LA_1LC0RE_---0LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_1LD1RF_1LE1RA_1RC0LE_---0RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13490_07 : ~halts (TM_from_str "1RB0LC_1LA1LE_1RD1LG_1RB0LF_---1RD_0LC0RC_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_1LD1RG_1LB0RF_---1LD_0RC0LC_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=11 d1=01 d1a=001 *)
Lemma sbc7_13490_08 : ~halts (TM_from_str "1RB0LC_1LA1LE_1RD1RF_0RE1RF_1LB0RD_0RG1RD_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F D [1] [1] [1] [1] [1;1] [0;1] [1;1] [0;0;1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13490_09 : ~halts (TM_from_str "1RB0LC_1LA1LF_0LD---_1RE1RG_0RA1RD_1LE0RF_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RF_0RD---_1LE1LG_0LA1LD_1RE0LF_1RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13490_10 : ~halts (TM_from_str "1RB0LC_1LA1LF_1LD---_1LE0LF_1LB0RG_0LA1RE_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RF_1RD---_1RE0RF_1RB0LG_0RA1LE_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13490_11 : ~halts (TM_from_str "1RB0LC_1LA1LF_1LD---_1LE0LF_1LB0RG_0LA1RG_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RF_1RD---_1RE0RF_1RB0LG_0RA1LG_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13490_12 : ~halts (TM_from_str "1RB0LC_1LA1LF_1LD---_1RE0LE_0LG0RA_1LG0RF_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RF_1RD---_1LE0RE_0RG0LA_1RG0LF_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13490_13 : ~halts (TM_from_str "1RB0LC_1LA1LF_1LD0LE_1RE---_0LG0RF_1LG0RG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RF_1RD0RE_1LE---_0RG0LF_1RG0LG_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13490_14 : ~halts (TM_from_str "1RB0LC_1LA1LF_1LD0RA_0RE0LE_0LA1LB_---1RG_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RF_1RD0LA_0LE0RE_0RA1RB_---1LG_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
