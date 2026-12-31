(* SBC7_14585.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14585) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14585_00 : ~halts (TM_from_str "1RB0RB_1RC1LF_0RD0LE_1LE1LG_0LB---_0LC1RG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RF_0LD0RE_1RE1RG_0RB---_0RC1LG_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14585_01 : ~halts (TM_from_str "1RB0RB_1RC1LF_1LD0LA_0LB1RE_---0RF_0LG1RC_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RF_1RD0RA_0RB1LE_---0LF_0RG1LC_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14585_02 : ~halts (TM_from_str "1RB0RB_1RC1LG_0LD0RF_1LB0RE_0RC0LD_1RD---_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14585_03 : ~halts (TM_from_str "1RB0RB_1RC1LG_1RD0LF_1RE0RD_1LF0RA_1LC0LF_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14585_04 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LE_0LC---_0RB1LF_1LG0LE_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14585_05 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LE_0LC---_0RE1LF_1LG0LE_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14585_06 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LE_0LC---_0RF1LF_1LG0LE_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14585_07 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LE_0LC---_1LF1LF_1LG0LE_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14585_08 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LE_0LC---_1RE1LF_1LG0LE_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14585_09 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LE_0LC---_1RF1LF_1LG0LE_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_14585_10 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LE_0LC0RE_0RG1LF_1LD0LE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A B [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_14585_11 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LE_0LC0RE_1RG1LF_1LD0LE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A B [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14585_12 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_0LE---_1LG0LF_0RB1LE_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14585_13 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_0LE---_1LG0LF_0RE1LE_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14585_14 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_0LE---_1LG0LF_0RF1LE_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
