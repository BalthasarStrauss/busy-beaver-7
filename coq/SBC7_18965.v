(* SBC7_18965.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18965) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18965_00 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RD0LC_0LE0RA_1LG1LC_1RA0LC_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1101 *)
Lemma sbc7_18965_01 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RG1LD_1RE0LB_1RA1LF_0LB0RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18965_02 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LB0RD_0RB1LE_0LF---_1LA0LB_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18965_03 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LB0RD_0RB1LE_0LF---_1LA0LF_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18965_04 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LD0LC_1RE0LA_0RF0RB_0RG---_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_0RD0RC_1LE0RA_0LF0LB_0LG---_1RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18965_05 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LE1RA_1LC1RE_1RB0LF_0RB1LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18965_06 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LE1RA_1LC1RE_1RB0LF_0RD1LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18965_07 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LF0RD_0RB1LE_0LF---_1LA0LB_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18965_08 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LF0RD_0RB1LE_0LF---_1LA0LF_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18965_09 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LF1RA_0LE1RF_0RB1LC_1RB0LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18965_10 : ~halts (TM_from_str "1RB0RD_1LC0RG_0RB0RD_0RB1LE_0LF---_1LA0LF_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18965_11 : ~halts (TM_from_str "1RB0RD_1LC0RG_0RD0RD_0RB1LE_0LF---_1LA0LB_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18965_12 : ~halts (TM_from_str "1RB0RD_1LC0RG_0RD0RD_0RB1LE_0LF---_1LA0LF_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18965_13 : ~halts (TM_from_str "1RB0RD_1LC0RG_1LA1RD_0RG0LE_1LB0LF_1LA---_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_1RA1LD_0LG0RE_1RB0RF_1RA---_1RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18965_14 : ~halts (TM_from_str "1RB0RD_1LC0RG_1LA1RD_0RG0LE_1LB0LF_1LA---_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_1RA1LD_0LG0RE_1RB0RF_1RA---_1RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
