(* SBC7_13409.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13409) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13409_00 : ~halts (TM_from_str "1RB0LC_0LC1RA_1RF0RD_0LE0RG_1LB1RC_0RE1LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13409_01 : ~halts (TM_from_str "1RB0LC_0LC1RB_0LD0RC_0RE0LG_1RF1LB_1LD0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LB_0RD0LC_0LE0RG_1LF1RB_1RD0LE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13409_02 : ~halts (TM_from_str "1RB0LC_0LC1RD_0LD1LA_1RE0LF_1LC0LB_0RG0RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LD_0RD1RA_1LE0RF_1RC0RB_0LG0LF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13409_03 : ~halts (TM_from_str "1RB0LC_0LC1RD_0LE0RD_1LB0RF_1RE0LB_1RG0RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F D [0] [0] [0] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13409_04 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA0RD_1LB1RE_0RA0RF_0LE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13409_05 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA0RD_1LB1RE_0RA0RF_0LE1RG_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13409_06 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA0RD_1LB1RE_0RA0RF_1RB0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13409_07 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA0RD_1LB1RE_0RA0RF_1RB1RG_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13409_08 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA0RD_1LB1RE_0RA0RF_1RD0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13409_09 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA0RD_1LB1RE_0RA0RF_1RD1RG_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13409_10 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA0RD_1LB1RE_0RA1RF_1LC1RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13409_11 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1LC_1RA1RE_1RF1RG_0RA0RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13409_12 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1LC_1RG1RE_0RF0RG_0LC---_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13409_13 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1LC_1RG1RE_0RF0RG_1LG---_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13409_14 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1RC_1LB1RE_0RA0RF_0LE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
