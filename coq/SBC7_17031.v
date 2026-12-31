(* SBC7_17031.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17031) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17031_00 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LA1RF_0LA0RB_0LF0LB_0RD0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17031_01 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LA1RF_0LA0RB_0LF0LB_0RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17031_02 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LA1RF_0LA0RB_0LF0RG_0RD1LA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17031_03 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LA1RF_0LA0RB_1LA0LF_0RD0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17031_04 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LA1RF_0RA0LA_0LF---_0RG0LB_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_17031_05 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LA1RF_1LE0LA_0LB0LB_0RG0LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RD_1RA1LF_1RE0RA_0RB0RB_0LG0RD_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_17031_06 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LA1RF_1LE0LA_1LA0LB_0RG0LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RD_1RA1LF_1RE0RA_1RA0RB_0LG0RD_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17031_07 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LA1RG_0LA0RB_0LF---_0LB0RE_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17031_08 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LA1RG_0LA0RB_0LF---_0LB0RE_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17031_09 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LA1RG_0LA0RB_0LF---_0LC0LB_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17031_10 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LA1RG_0LA0RB_0LF---_0RC0LF_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17031_11 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LA1RG_0LA0RB_0LF---_0RD0LB_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17031_12 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LA1RG_0LA0RB_0LF---_1RB0LB_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17031_13 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LA1RG_0LA0RB_0LF1LE_---0LB_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17031_14 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LA1RG_0LE0RB_1RF0LB_0RC---_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
