(* SBC7_13405.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13405) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13405_00 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LA1RD_1RE0RA_0RB1LD_1RG---_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13405_01 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LD1RC_1RE0LC_1RG0RA_0RE1LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13405_02 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LE0RD_0RB0LC_1RB1LG_1RC---_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13405_03 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LE0RD_0RB0LD_1RB1LG_1RC---_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13405_04 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LE0RD_0RB1LG_1RB1LG_1RC---_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13405_05 : ~halts (TM_from_str "1RB0LC_0LC0RF_1RF1LD_0LE0LF_0RB1LD_0RG---_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13405_06 : ~halts (TM_from_str "1RB0LC_0LC0RF_1RF1LD_0LE0LF_0RB1RB_0RG---_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13405_07 : ~halts (TM_from_str "1RB0LC_0LC0RF_1RF1LD_0LE1RA_0RB1RG_0RG---_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13405_08 : ~halts (TM_from_str "1RB0LC_0LC0RF_1RF1RD_0LE0LF_0RB1LD_0RG---_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13405_09 : ~halts (TM_from_str "1RB0LC_0LC0RF_1RF1RD_0LE1RA_0RB1LD_0RG---_1LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13405_10 : ~halts (TM_from_str "1RB0LC_0LC0RF_1RF1RD_0LE1RA_0RB1LD_0RG---_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13405_11 : ~halts (TM_from_str "1RB0LC_0LC0RG_0LA1LD_1LE0LE_0RF0LG_1LB1RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LG_0RA1RD_1RE0RE_0LF0RG_1RB1LB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13405_12 : ~halts (TM_from_str "1RB0LC_0LC0RG_0LA1LD_1LE0LE_0RF0RF_1LB1RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LG_0RA1RD_1RE0RE_0LF0LF_1RB1LB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13405_13 : ~halts (TM_from_str "1RB0LC_0LC0RG_0LA1LD_1LE1LB_0RF0RF_1LB1RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LG_0RA1RD_1RE1RB_0LF0LF_1RB1LB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_13405_14 : ~halts (TM_from_str "1RB0LC_0LC0RG_0LF0RD_1RE1LC_1LD0LB_1LG---_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LG_0RF0LD_1LE1RC_1RD0RB_1RG---_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.
