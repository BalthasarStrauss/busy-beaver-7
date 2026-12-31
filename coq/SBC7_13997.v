(* SBC7_13997.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13997) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13997_00 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0RE---_0RC1LF_0LA1RG_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13997_01 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0RE0RG_0RC1LF_0LA1RD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13997_02 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0RE0RG_0RC1LF_0LA1RD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_13997_03 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_1LA---_1LC1LG_0LE0LE_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD1LA_1RA---_1RC1RG_0RE0RE_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_13997_04 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_1LA---_1LC1LG_1LC0LB_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD1LA_1RA---_1RC1RG_1RC0RB_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13997_05 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RD_0RA0RG_1LA1RE_1RD---_1LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13997_06 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RF_0LA---_0RC0LD_1LB0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13997_07 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RF_0LA0RE_0RC0LB_0RD1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13997_08 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RF_0LA0RE_0RC1RG_0RD0LA_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13997_09 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RG_0LA0RB_1RC0LB_0LE---_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13997_10 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RG_0LA0RB_1RC0LB_0LE---_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13997_11 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RG_0LA0RB_1RC0LB_0LE---_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13997_12 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RG_0LA0RB_1RC0LB_0LE---_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13997_13 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RG_0LA0RB_1RC0LB_0LE---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13997_14 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RG_0LA0RB_1RC0LB_0LG---_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
