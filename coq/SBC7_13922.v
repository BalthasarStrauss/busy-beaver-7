(* SBC7_13922.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13922) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13922_00 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RB_0RC1LD_1RE1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13922_01 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_0RC0LD_0RG---_1RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13922_02 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RF_0RC1LD_1RB0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13922_03 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RG_0RC1LD_1RB1RD_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13922_04 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA1LG_0RC0LE_0RD1RD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13922_05 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA1LG_0RC1RD_0RD1RB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13922_06 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA1LG_0RC1RD_0RD1RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13922_07 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA1RB_0RC0LD_0RG---_1RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13922_08 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA1RE_0RC0LD_0RG---_1RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13922_09 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA1RG_0RC0LB_0RD0LA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13922_10 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA1RG_0RC0LB_0RD0LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_13922_11 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA1RG_0RC0LB_0RD1RD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13922_12 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA1RG_0RC0LE_0RD0LA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13922_13 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA1RG_0RC0LE_0RD0LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_13922_14 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA1RG_0RC0LE_0RD1RD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.
