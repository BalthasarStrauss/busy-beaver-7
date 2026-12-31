(* SBC7_19347.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19347) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19347_00 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_1RE0LA_1LD0LG_0RB0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19347_01 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RG_0RE0LA_0LF---_1LA0RC_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19347_02 : ~halts (TM_from_str "1RB1LA_1RC1LE_1LD1RF_1RB0LA_0RC0LD_1RE0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19347_03 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD0RG_1RE1RC_1LF0LB_1LA0LE_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19347_04 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD0RG_1RE1RC_1LF0LB_1RA0LE_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19347_05 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD1RF_0LA---_0RC0LA_0RB0RG_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19347_06 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD1RF_0LE1RF_---0LA_0RD0RG_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_19347_07 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD---_1RE1RG_0LA0RA_0RD0LE_0RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [1] [0] [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19347_08 : ~halts (TM_from_str "1RB1LA_1RC1RB_1LD0RB_0LA0LE_1LF1LC_---0LG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LB_1RD0LB_0RA0RE_1RF1RC_---0RG_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19347_09 : ~halts (TM_from_str "1RB1LA_1RC1RB_1LD0RB_0LA0LE_1LF1LC_---0LG_0LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LB_1RD0LB_0RA0RE_1RF1RC_---0RG_0RD1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=1 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19347_10 : ~halts (TM_from_str "1RB1LA_1RC1RB_1LD0RC_1LE0LA_0LD0LF_1RG1LF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LB_1RD0LC_1RE0RA_0RD0RF_1LG1RF_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 1%nat C E D [0] [1] [0] [1] [0;1] [1;1] [0;0] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19347_11 : ~halts (TM_from_str "1RB1LA_1RC1RB_1LD0RF_1RA0LE_0LC1LD_0RB0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01111 d1=11111 d1a=1 *)
Lemma sbc7_19347_12 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LB0LG_1RE0RF_1LA0RB_---0RG_1LG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [1] [1;1;1;1] [1] [0;1;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19347_13 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LA---_0RF0LE_0RB1LF_0LG0RE_1RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19347_14 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LA1RD_1RE0RC_1RF0LG_0LE---_1RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
