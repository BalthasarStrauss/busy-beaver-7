(* SBC7_18303.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18303) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18303_00 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RF_0LB1LB_0LA0RB_0RE0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18303_01 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RF_0LB1LB_0LA0RB_0RE1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18303_02 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RF_0LB1LB_0LA0RG_0RE0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18303_03 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RF_0LB1LB_0LA0RG_0RE0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18303_04 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RF_0LB1LB_0LA0RG_0RE1RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18303_05 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD1RF_0LB1LB_0LA0RG_0RE1RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18303_06 : ~halts (TM_from_str "1RB0LB_0RC1LF_0LD1LD_0RE---_1LF1RA_0LA0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18303_07 : ~halts (TM_from_str "1RB0LB_0RC1LF_0LD1LD_0RE0RG_1LF1RA_0LA0RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18303_08 : ~halts (TM_from_str "1RB0LB_0RC1LF_0LD1LD_0RE0RG_1LF1RA_0LA0RD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B E [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18303_09 : ~halts (TM_from_str "1RB0LB_0RC1LF_0LD1LD_0RE0RG_1LF1RA_0LA1RC_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B E [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_18303_10 : ~halts (TM_from_str "1RB0LB_0RC1LF_0LD1LD_0RE1RG_1LF1RA_0LA0RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18303_11 : ~halts (TM_from_str "1RB0LB_0RC1LF_0LD1LG_0RE---_1LF1RA_0LA0RG_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18303_12 : ~halts (TM_from_str "1RB0LB_0RC1LF_0LD1LG_0RE0RG_1LF1RA_0LA0RD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18303_13 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD0LD_0RE0RG_1RA1LF_0LA0RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18303_14 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1LE_0LA0RG_0RE1RA_0LA0RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
