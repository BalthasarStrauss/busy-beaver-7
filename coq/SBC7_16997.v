(* SBC7_16997.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16997) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16997_00 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RA_0LA1LA_1LF---_0LB0RG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16997_01 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RA_0LA1LA_1LF---_1RD0RG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16997_02 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RA_0LA1LD_1LF---_0RD0RG_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16997_03 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RA_0LA1LF_0LD---_0LA0RG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16997_04 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RA_0LA1RG_0LE1LD_---0RG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16997_05 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RF_1LA0RB_0RC0LE_0RD0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16997_06 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RF_1LA0RB_0RC0LE_0RD1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16997_07 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RF_1LA0RE_0RC0LE_0RD0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16997_08 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RF_1LA0RE_0RC0LE_0RD1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16997_09 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RF_1LA0RG_0RC0LE_0RD1RB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16997_10 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RF_1LA0RG_0RC0LE_0RD1RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16997_11 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RF_1LA0RG_0RC0LE_0RD1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16997_12 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RG_0LA0RB_0LB---_0RC0LB_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16997_13 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RG_0LA0RB_0LB---_0RC0LF_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16997_14 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD1RG_0LA0RB_0LB---_0RC1LD_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
