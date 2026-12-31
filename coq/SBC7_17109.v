(* SBC7_17109.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17109) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17109_00 : ~halts (TM_from_str "1RB1RE_1RC1LB_1RD1RF_1LE---_1LG0LB_0LG1LE_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17109_01 : ~halts (TM_from_str "1RB1RE_1RC1LD_0RD0RG_0RE0LE_1LA1LF_---0LA_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17109_02 : ~halts (TM_from_str "1RB1RE_1RC1LD_0RD0RG_0RE0LE_1LF---_1RB0LA_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17109_03 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LD1LF_---0LA_0LC1RB_0LG0RE_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RD_1RD1RF_---0RA_0RC1LB_0RG0LE_1LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_17109_04 : ~halts (TM_from_str "1RB1RE_1RC1LD_1RD---_1LE0RD_0RA1RF_1LG0LF_0LB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D E [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17109_05 : ~halts (TM_from_str "1RB1RE_1RC1LE_0LD0RG_1LB0LA_0RF1RD_0RC0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17109_06 : ~halts (TM_from_str "1RB1RE_1RC1LE_0LD0RG_1LB0LA_0RF1RD_0RC0LF_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17109_07 : ~halts (TM_from_str "1RB1RE_1RC1LE_0RD---_1LA1RE_0RG0LF_0RG1LA_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17109_08 : ~halts (TM_from_str "1RB1RE_1RC1LE_0RD---_1LA1RE_0RG0LF_1RC1LA_0LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17109_09 : ~halts (TM_from_str "1RB1RE_1RC1LE_0RD---_1LA1RF_1RC0LF_0RG1LA_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17109_10 : ~halts (TM_from_str "1RB1RE_1RC1LE_0RD---_1LE1RF_0LB1LC_0RG0LA_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17109_11 : ~halts (TM_from_str "1RB1RE_1RC1LE_0RD---_1LE1RF_0LF0LF_0RG1LA_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17109_12 : ~halts (TM_from_str "1RB1RE_1RC1LE_0RD0LC_0LE0RG_1LF0RC_1RD1LA_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17109_13 : ~halts (TM_from_str "1RB1RE_1RC1LE_0RD0LE_0LE0RG_1LF0RC_1RD1LA_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17109_14 : ~halts (TM_from_str "1RB1RE_1RC1LE_0RD0LE_1LA0RG_1LF0RC_1RD1LA_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
