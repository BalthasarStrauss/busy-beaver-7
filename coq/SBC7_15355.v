(* SBC7_15355.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15355) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15355_00 : ~halts (TM_from_str "1RB1LB_0RC1RF_0RD0LC_0LE0RG_1LA0RC_0LD0RA_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15355_01 : ~halts (TM_from_str "1RB1LB_0RC1RF_0RD0LC_0LE0RG_1LA0RC_0LD0RF_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15355_02 : ~halts (TM_from_str "1RB1LB_0RC1RF_0RD0LC_0LE0RG_1LA1LB_0LD0RC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15355_03 : ~halts (TM_from_str "1RB1LB_0RC1RF_0RD0LE_0LE0RG_1LA0RC_0LD0RA_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15355_04 : ~halts (TM_from_str "1RB1LB_0RC1RF_0RD0LE_0LE0RG_1LA0RC_0LD0RF_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15355_05 : ~halts (TM_from_str "1RB1LB_0RC1RF_0RD0LE_1LB0RG_1LA0RC_0LD0RC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15355_06 : ~halts (TM_from_str "1RB1LB_0RC1RF_0RD0LE_1LB0RG_1LA0RC_0LD0RF_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15355_07 : ~halts (TM_from_str "1RB1LB_0RC1RF_0RD0LE_1LB0RG_1LA1LB_0LD0RC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15355_08 : ~halts (TM_from_str "1RB1LB_0RC1RF_1LD1RE_0LA0RB_0RD1LG_---0LE_0LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15355_09 : ~halts (TM_from_str "1RB1LB_0RC1RF_1LD1RE_0LA0RB_0RD1LG_---0LE_0LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15355_10 : ~halts (TM_from_str "1RB1LB_0RC1RG_1LD0LA_1RE0LE_1LA0RF_1LG0RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [0] [1;0] [0] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15355_11 : ~halts (TM_from_str "1RB1LB_0RC1RG_1RD0RE_0LA0RG_1LF---_0LD0RC_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A G C [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15355_12 : ~halts (TM_from_str "1RB1LB_0RC1RG_1RD0RE_0LA0RG_1LF---_0LD0RC_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15355_13 : ~halts (TM_from_str "1RB1LB_0RC1RG_1RD1RE_0RE0RA_0RF0LE_1LG0RB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C F C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15355_14 : ~halts (TM_from_str "1RB1LB_1LA1LC_0RD1LD_1RE0LF_1LA0RC_0LB0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RA1RC_0LD1RD_1LE0RF_1RA0LC_0RB0RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.
