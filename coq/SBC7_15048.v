(* SBC7_15048.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15048) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15048_00 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RD0LB_1LA0RE_1RA0LB_0RD---_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15048_01 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RD0LB_1LA0RE_1RA0LB_0RD---_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15048_02 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RD0LB_1LA0RE_1RA1LG_0RD---_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15048_03 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RD0LB_1LC0RE_1RA1RC_0RD0LD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15048_04 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RD0LB_1LC0RE_1RA1RC_0RD0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15048_05 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RD0LB_1LC0RE_1RA1RC_0RD1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15048_06 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RD0LB_1LF0RE_1RA1RA_0RD---_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15048_07 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RD0LB_1LF0RE_1RA1RC_0RD0LB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15048_08 : ~halts (TM_from_str "1RB0RF_1LC1RB_0LF1LD_0LE0LC_1LF0RA_1RE0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0RF1RD_0RE0RC_1RF0LA_1LE0RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15048_09 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RC1LD_0LE0LC_1LF0RA_1RE0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LC1RD_0RE0RC_1RF0LA_1LE0RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15048_10 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LE1RD_0LA0RB_1LD1LF_0LC0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RE1LD_0RA0LB_1RD1RF_0RC0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15048_11 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LG1LD_1RE0LC_---1RA_0LA0RD_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RG1RD_1LE0RC_---1LA_0RA0LD_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15048_12 : ~halts (TM_from_str "1RB0RF_1LC1RB_1RA1LD_0LE0LC_0LF1LG_0RB0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1LA1RD_0RE0RC_0RF1RG_0LB0RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15048_13 : ~halts (TM_from_str "1RB0RF_1LC1RC_0LE0RD_1RA0RB_0LD1LE_0LG1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D C [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_15048_14 : ~halts (TM_from_str "1RB0RF_1LC1RC_0RA0LD_0LE1RD_0RB1LG_0LG---_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
