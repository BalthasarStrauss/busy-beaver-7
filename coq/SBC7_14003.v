(* SBC7_14003.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14003) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14003_00 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RF_0LA---_0RC0LB_1RG0RD_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14003_01 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RF_0LA---_0RC1RD_0RG0LB_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_14003_02 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RF_0LA0RA_1LD1LA_0RA0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;0;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_14003_03 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RF_0LA0RA_1LD1LA_0RA1RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;0;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14003_04 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RF_0LA0RB_0RC0LB_0LB1RD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14003_05 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RF_0LA0RB_0RC0LB_0RD0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14003_06 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RF_0LA0RB_0RC0LB_0RD0LB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14003_07 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RF_0LA0RB_0RC0LB_0RD1LB_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14003_08 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RF_0LA0RB_0RC0LB_0RD1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14003_09 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RF_0LA0RB_0RC0LB_1LB0LA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14003_10 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RF_0LA0RB_0RC0LB_1LB0LE_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14003_11 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RF_0LA0RB_0RC0LE_0LB0LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14003_12 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RF_0LA0RB_0RC0LE_0LB0LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14003_13 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RF_0LA0RB_0RC0LE_0RD0LB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14003_14 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD1RF_0LA0RB_0RC0LE_0RD1LB_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
