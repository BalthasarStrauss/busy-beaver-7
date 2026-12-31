(* SBC7_17929.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17929) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17929_00 : ~halts (TM_from_str "1RB---_0RC1LE_0RD0LA_1LA0RC_0LG0LF_1RG0LB_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_0LD0RA_1RA0LC_0RG0RF_1LG0RB_1RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17929_01 : ~halts (TM_from_str "1RB---_0RC1LE_1LD0RG_0RB0LE_0LF0LA_0RG1LC_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD0LG_0LB0RE_0RF0RA_0LG1RC_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17929_02 : ~halts (TM_from_str "1RB---_0RC1LE_1LD0RG_0RB0LE_0LF0LA_1RB1LC_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD0LG_0LB0RE_0RF0RA_1LB1RC_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17929_03 : ~halts (TM_from_str "1RB---_0RC1LE_1LD0RG_0RB0LE_0LF0LA_1RB1LC_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1RD0LG_0LB0RE_0RF0RA_1LB1RC_0RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17929_04 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LA_1LB0RC_1LF1LG_0LD0LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RA_1RB0LC_1RF1RG_0RD0RE_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_17929_05 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0LF_0LB0RF_0LB0LA_1LG0RE_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD0RF_0RB0LF_0RB0RA_1RG0LE_1RC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17929_06 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0LG_0LE0LD_0RF1LC_0LA1RB_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1RD0RG_0RE0RD_0LF1RC_0RA1LB_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_17929_07 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RF_0LE0LB_0RF1LC_0LA0LG_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1RD0LF_0RE0RB_0LF1RC_0RA0RG_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_17929_08 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RF_0LE0LB_1RB1LC_0LA0LG_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1RD0LF_0RE0RB_1LB1RC_0RA0RG_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_17929_09 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RF_0LE0LB_1RB1LC_0LE0LG_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1RD0LF_0RE0RB_1LB1RC_0RE0RG_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17929_10 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RF_0LE0LF_1RB1LC_0LE0LG_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1RD0LF_0RE0RF_1LB1RC_0RE0RG_0LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17929_11 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RF_0LE0LF_1RB1LC_0LE0LG_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1RD0LF_0RE0RF_1LB1RC_0RE0RG_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17929_12 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0LG_0LE1RF_0RF1LC_0LA1RB_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD0RG_0RE1LF_0LF1RC_0RA1LB_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17929_13 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0RD_0LE0LF_1RB1LC_0RA0LG_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD0LD_0RE0RF_1LB1RC_0LA0RG_0RE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17929_14 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0RD_0LE0LG_0RF1LC_0LA1LD_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD0LD_0RE0RG_0LF1RC_0RA1RD_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
