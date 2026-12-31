(* SBC7_12990.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12990) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12990_00 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RB_0RD1RF_1RG---_0RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_12990_01 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RB_1LC1RF_0RD0RG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_12990_02 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RB_1RF0LA_0RD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12990_03 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RE_1RF0RG_1RA1LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12990_04 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RF_0LF1RF_0RC1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12990_05 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RF_0RD0LA_0LG---_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12990_06 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RF_0RD0LB_0RG---_1LB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12990_07 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RF_0RD0LG_0LG---_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12990_08 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RF_0RD0LG_0RC---_0LB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12990_09 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RF_0RD0RG_0RC0LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12990_10 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RF_0RD0RG_0RC1RA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12990_11 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RF_0RD1LG_0LG---_0RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12990_12 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RF_0RD1LG_0RC---_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12990_13 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RF_1LC0RD_0RG---_1LF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12990_14 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RG_1LE1RF_0LA0RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
