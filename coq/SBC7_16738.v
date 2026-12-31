(* SBC7_16738.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16738) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16738_00 : ~halts (TM_from_str "1RB1RC_0RC0RF_0RD0LC_1LE0RG_1LA1RC_---1LG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16738_01 : ~halts (TM_from_str "1RB1RC_0RC0RF_0RD0LC_1LE0RG_1LF---_1RB1RC_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16738_02 : ~halts (TM_from_str "1RB1RC_0RC0RF_0RD0LG_1LE0RG_1LA1LG_---1LG_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E C G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16738_03 : ~halts (TM_from_str "1RB1RC_0RC0RF_0RD0LG_1LE0RG_1LA1LG_---1RC_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E C G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16738_04 : ~halts (TM_from_str "1RB1RC_0RC0RF_0RD0LG_1LE0RG_1LA1RC_---1LG_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E C G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_16738_05 : ~halts (TM_from_str "1RB1RC_0RC0RF_0RD0LG_1LE1LA_1LA1LF_0RA1LF_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F D A [1] [0] [1;0] [0] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16738_06 : ~halts (TM_from_str "1RB1RC_0RC0RF_0RD0LG_1LE1LA_1LA1LF_0RA1RC_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E C F [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_16738_07 : ~halts (TM_from_str "1RB1RC_0RC0RF_0RD0LG_1LE1LA_1LA1RF_0RA1LF_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F D A [1] [0] [1;0] [0] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16738_08 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD1LE_1LA0LG_1LB0LC_0LB1RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LF_1RD1RE_1RA0RG_1RB0RC_0RB1LB_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16738_09 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD1LE_1LA0LG_1LB0LC_0LF1RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LF_1RD1RE_1RA0RG_1RB0RC_0RF1LB_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16738_10 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD1LE_1LA0LG_1LB0LC_1LD1RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LF_1RD1RE_1RA0RG_1RB0RC_1RD1LB_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16738_11 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD1LE_1LA1LG_1LB0LC_0LB1RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LF_1RD1RE_1RA1RG_1RB0RC_0RB1LB_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16738_12 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD1LE_1LA1LG_1LB0LC_1LD1RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0LF_1RD1RE_1RA1RG_1RB0RC_1RD1LB_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16738_13 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD1RA_0LA0RE_0RB0LC_0LF1LG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16738_14 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD1RA_0LA0RE_1LG0LC_0LE---_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
