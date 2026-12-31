(* SBC7_20127.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20127) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20127_00 : ~halts (TM_from_str "1RB1RC_1RC0LC_0RD0RF_1LE1RB_0LB1LA_0LD0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20127_01 : ~halts (TM_from_str "1RB1RC_1RC0LC_1LD0RE_0LB0LA_1RF1RC_0RC0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20127_02 : ~halts (TM_from_str "1RB1RC_1RC0LC_1LD0RE_0LB0LA_1RF1RC_0RC0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20127_03 : ~halts (TM_from_str "1RB1RC_1RC0LD_0LB1RE_1LB1RD_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=100101 d1=100110 d1a=- *)
Lemma sbc7_20127_04 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LB0RE_0LF1LB_0RA---_1LG0RA_1LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C B [0] [1] [1;0;0] [1] [1;0;0;1;0;1] [1;0;0;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20127_05 : ~halts (TM_from_str "1RB1RC_1RC0LE_0RD0LB_1LE0RE_0LF1LG_1RC1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0RE_0LD0RB_1RE0LE_0RF1RG_1LC1RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_20127_06 : ~halts (TM_from_str "1RB1RC_1RC0LE_0RD0RA_1LA1RG_0RA1LF_1LB0RE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A D [1] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20127_07 : ~halts (TM_from_str "1RB1RC_1RC0LE_1RD1RE_1LC1RF_0LA1LB_0RA0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20127_08 : ~halts (TM_from_str "1RB1RC_1RC0LE_1RD1RE_1LC1RF_0LA1LB_0RA0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20127_09 : ~halts (TM_from_str "1RB1RC_1RC0LE_1RD1RE_1LC1RF_0LA1LB_0RA1RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20127_10 : ~halts (TM_from_str "1RB1RC_1RC0LE_1RD1RG_1LB1RF_0LA1LB_0RA0LA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_20127_11 : ~halts (TM_from_str "1RB1RC_1RC0LF_0RD0RA_0LE1RG_1LB0RF_0RA1LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A D [1] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20127_12 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD1RF_1LB1RE_0RA1RD_0LA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20127_13 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD1RG_1LB1RE_0RA1RD_0LA1LB_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20127_14 : ~halts (TM_from_str "1RB1RC_1RC0LG_1LD0RC_0RA0LE_1LB1LF_1LA---_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0RG_1RD0LC_0LA0RE_1RB1RF_1RA---_0RD1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
