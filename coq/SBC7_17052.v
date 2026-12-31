(* SBC7_17052.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17052) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17052_00 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LD1RF_0LA---_0LE0LB_0RG0RE_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17052_01 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LD1RF_0LA---_0LF0RG_1LA0LB_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17052_02 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LD1RF_0LA---_1LC0LB_0RG0LE_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17052_03 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LD1RF_0LA0RB_0LE0LB_0RD0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17052_04 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LD1RF_0LA0RB_0LE0LB_0RD0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17052_05 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LD1RF_0LA0RB_0LE0LB_0RD0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17052_06 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LD1RF_0LA0RB_0LE0LB_0RD1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17052_07 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LD1RF_0LA0RB_0LF0LB_0RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17052_08 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LD1RF_0LA0RG_0LE0LB_0RD0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17052_09 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LD1RF_0LA0RG_0LE0LB_0RD0RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17052_10 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LD1RF_0LA0RG_0LE0LB_0RD1RB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17052_11 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LD1RF_0LA0RG_0LF0RD_1LA0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17052_12 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LD1RF_0LA0RG_1LC0LB_0RD0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17052_13 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LD1RF_0LE---_1RB0LB_0RG1LA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17052_14 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LD1RF_0LE---_1RB0LB_0RG1LA_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
