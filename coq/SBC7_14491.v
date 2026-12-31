(* SBC7_14491.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14491) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0100 d1=1011 d1a=1011 *)
Lemma sbc7_14491_00 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RD0LB_1RB1RE_0RF---_1RA1RD_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [1] [1;0] [1] [0;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14491_01 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RD0LD_1RE0RA_0LF0LD_---1LB_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LD0RD_1LE0LA_0RF0RD_---1RB_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14491_02 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RD1LD_0RE0RA_1RB0LF_1LB---_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RG_1LD1RD_0LE0LA_1LB0RF_1RB---_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_14491_03 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF0RD_1RE0LE_1LB0RC_0LC1RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_14491_04 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RG0LD_0RE1LE_0RF0LB_1RA1LD_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14491_05 : ~halts (TM_from_str "1RB0RA_1LC0RA_---0LD_1LE0LG_1RA0LF_1LG0RA_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_---0RD_1RE0RG_1LA0RF_1RG0LA_1RE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14491_06 : ~halts (TM_from_str "1RB0RA_1LC0RA_---0LD_1LE0LG_1RA0LF_1LG0RE_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_---0RD_1RE0RG_1LA0RF_1RG0LE_1RE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14491_07 : ~halts (TM_from_str "1RB0RA_1LC0RA_---0LD_1LE0LG_1RF0LF_1LG0RA_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_---0RD_1RE0RG_1LF0RF_1RG0LA_1RE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14491_08 : ~halts (TM_from_str "1RB0RA_1LC0RA_---0LD_1LE1RG_1RA0LF_1LD0RG_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_---0RD_1RE1LG_1LA0RF_1RD0LG_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14491_09 : ~halts (TM_from_str "1RB0RA_1LC0RA_---0LD_1LE1RG_1RB0LF_1LD0RG_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_---0RD_1RE1LG_1LB0RF_1RD0LG_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14491_10 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LF0LD_1LE0LC_1LC1LF_1RC1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0RF0RD_1RE0RC_1RC1RF_1LC1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14491_11 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LF0LD_1LE1LB_1LC0LG_1RC1RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0RF0RD_1RE1RB_1RC0RG_1LC1LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_14491_12 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RB0LD_1LE0LG_1RB0LF_1LD0RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LB0RD_1RE0RG_1LB0RF_1RD0LC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0;1;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14491_13 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RB0LD_1LE1LB_1LF0LG_1RB0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LB0RD_1RE1RB_1RF0RG_1LB0RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14491_14 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RB0LD_1LE1RG_1RA0LF_1LD0RC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LB0RD_1RE1LG_1LA0RF_1RD0LC_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
