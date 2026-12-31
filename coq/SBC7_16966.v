(* SBC7_16966.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16966) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16966_00 : ~halts (TM_from_str "1RB1RE_0RC0LB_1LD1RF_0LA0RG_0LB0RD_1LA1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16966_01 : ~halts (TM_from_str "1RB1RE_0RC0LB_1LD1RF_0LA0RG_0LB0RD_1LF1RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16966_02 : ~halts (TM_from_str "1RB1RE_0RC0LB_1LD1RF_0LA0RG_0LB1LB_0RD1RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16966_03 : ~halts (TM_from_str "1RB1RE_0RC0LB_1LD1RF_0LA0RG_0LB1LB_0RD1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16966_04 : ~halts (TM_from_str "1RB1RE_0RC0LB_1LD1RF_0LA0RG_0LB1RA_0RD0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16966_05 : ~halts (TM_from_str "1RB1RE_0RC0LB_1LD1RF_0LA0RG_0LB1RB_0RD1LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16966_06 : ~halts (TM_from_str "1RB1RE_0RC0LB_1LD1RF_0LA0RG_0LB1RB_0RD1LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16966_07 : ~halts (TM_from_str "1RB1RE_0RC0LB_1LD1RF_0LA0RG_0LB1RF_0RD1RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16966_08 : ~halts (TM_from_str "1RB1RE_0RC0LB_1LD1RF_0LA0RG_0LB1RF_0RD1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16966_09 : ~halts (TM_from_str "1RB1RE_0RC0LB_1LD1RF_0LA0RG_0LB1RG_0RD1LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16966_10 : ~halts (TM_from_str "1RB1RE_0RC0LB_1LD1RF_0LA0RG_0LE0LB_0RD0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16966_11 : ~halts (TM_from_str "1RB1RE_0RC0LB_1LD1RF_0LA0RG_0LE0LB_0RD0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16966_12 : ~halts (TM_from_str "1RB1RE_0RC0LB_1LD1RF_0LA0RG_0LE0LB_0RD0RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16966_13 : ~halts (TM_from_str "1RB1RE_0RC0LB_1LD1RF_0LA0RG_0LE0LB_0RD1RB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16966_14 : ~halts (TM_from_str "1RB1RE_0RC0LB_1LD1RF_0LA0RG_0LE0LB_0RD1RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
