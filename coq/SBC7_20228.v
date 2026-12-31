(* SBC7_20228.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20228) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20228_00 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LD1RG_0LA---_0LF0RB_1LC0LB_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20228_01 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LD1RG_0LA---_0LF0RB_1LC0LB_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_20228_02 : ~halts (TM_from_str "1RB1RE_0RC1RE_0LC1LD_1LE1RD_1RF0LG_0LC0RA_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E A [1] [1] [0;1] [1] [1;0;1;1] [0;0;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20228_03 : ~halts (TM_from_str "1RB1RE_0RC1RE_1LD1RF_0LA0RB_0LE0LB_0RD0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20228_04 : ~halts (TM_from_str "1RB1RE_0RC1RE_1LD1RG_0LA---_0LF0RB_1LC0LB_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20228_05 : ~halts (TM_from_str "1RB1RE_0RC1RE_1LD1RG_0LA0RB_0LF---_0LB0RE_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20228_06 : ~halts (TM_from_str "1RB1RE_0RC1RF_1LD1RG_0LA0RB_0LB0RF_0LE---_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20228_07 : ~halts (TM_from_str "1RB1RE_0RC1RG_1RD---_1LE1RE_0RG0LF_1LA1LE_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20228_08 : ~halts (TM_from_str "1RB1RE_0RC1RG_1RD0RG_1LE1RE_0RC0LF_1LA1LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_20228_09 : ~halts (TM_from_str "1RB1RE_0RC1RG_1RD1LG_0LA0LF_1LD0LC_1LA0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LG_1LD1RG_0RA0RF_1RD0RC_1RA0LA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G F [1] [1] [0;0;1] [1] [0;0;0;1;0;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_20228_10 : ~halts (TM_from_str "1RB1RE_1LB0LC_0LD1LC_1RD1RA_1LG1RF_---0RG_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20228_11 : ~halts (TM_from_str "1RB1RE_1LB0LC_0LD1LG_1RE1LF_0RF0LB_1LC0RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RB0RC_0RD1RG_1LE1RF_0LF0RB_1RC0LC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20228_12 : ~halts (TM_from_str "1RB1RE_1LB0LC_1RA0LD_1LC1RD_1RF1RG_1RB0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20228_13 : ~halts (TM_from_str "1RB1RE_1LB0RC_1RA0LD_1LC1LD_1RF1RG_0RC0RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20228_14 : ~halts (TM_from_str "1RB1RE_1LB0RC_1RA0LD_1LC1RD_1RF0RG_0RC0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
