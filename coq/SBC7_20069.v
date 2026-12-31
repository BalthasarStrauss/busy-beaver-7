(* SBC7_20069.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20069) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20069_00 : ~halts (TM_from_str "1RB1RB_1RC1RE_1LD1RC_1LF1LE_0LG0LD_0RA---_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1LE_1RD1LC_1RF1RE_0RG0RD_0LA---_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_20069_01 : ~halts (TM_from_str "1RB1RB_1RC1RE_1RD0RB_1LC1RA_1LF0LG_---0LE_1LD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C B [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_20069_02 : ~halts (TM_from_str "1RB1RB_1RC1RE_1RD0RB_1LC1RA_1LF0LG_---0LE_1LD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C B [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_20069_03 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD0RA_0LF0LE_1LB0LC_0RG0RC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;1] [1] [0;0;1;1] [0;1;1;1] [1;1;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20069_04 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD1RE_1RA0LC_1LD0RB_1RG0LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_20069_05 : ~halts (TM_from_str "1RB1RB_1RC1RG_0LD0RA_1LE1RD_1LB0LF_1RA0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_20069_06 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD0RA_0LF0LE_---0LC_1LB0RC_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;1] [1] [0;0;1;1] [0;1;1;1] [1;1;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_20069_07 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD0RA_0LF0LE_---1LC_1LB0RC_0RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;1] [1] [0;0;1;1] [0;1;1;1] [1;1;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_20069_08 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD0RA_0LF0LE_---1LC_1LB0RG_0RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;1] [1] [0;0;1;1] [0;1;1;1] [1;1;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_20069_09 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD0RA_1LB0LE_1RA0LF_1LD1RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [1;0] [0] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_20069_10 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD0RA_1LB0LE_1RA0LF_1LD1RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [1;0] [0] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20069_11 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD1RE_1RA0LC_0LF0RB_---1RC_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20069_12 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD1RF_1RA1RE_---0LC_1LE0RB_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20069_13 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD1RF_1RA1RE_---0LC_1LE0RB_0RG0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20069_14 : ~halts (TM_from_str "1RB1RC_0LA---_0LC1LD_1LE0LB_1RF0RC_0RB1RG_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
