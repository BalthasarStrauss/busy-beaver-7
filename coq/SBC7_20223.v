(* SBC7_20223.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20223) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20223_00 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LD1RF_0LE0RG_1RB0LB_0RD1LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20223_01 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LD1RG_0LA0RE_0LF0RB_---0LB_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20223_02 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LD1RG_0LE0RF_1RF0LB_0RC---_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_20223_03 : ~halts (TM_from_str "1RB1RE_0RC1LE_0RD0RB_1RE1RA_0RF0LG_1LD---_0LA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20223_04 : ~halts (TM_from_str "1RB1RE_0RC1LE_1LD0RA_0RB---_0LF1RG_1LG0LC_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_20223_05 : ~halts (TM_from_str "1RB1RE_0RC1LE_1LD0RF_0LA1LB_0LB0RG_0RD1RA_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F C [0] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_20223_06 : ~halts (TM_from_str "1RB1RE_0RC1LE_1LD0RG_0LA0LB_0LF0LC_---1LC_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1RE_1RD0LG_0RA0RB_0RF0RC_---1RC_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_20223_07 : ~halts (TM_from_str "1RB1RE_0RC1LE_1LD1LF_0LA0RF_0LB1RG_0RD1RA_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [1] [0;1;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20223_08 : ~halts (TM_from_str "1RB1RE_0RC1LE_1LD1RA_0LA---_0LF0RE_0RB0LG_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20223_09 : ~halts (TM_from_str "1RB1RE_0RC1LE_1LD1RA_0LA---_0LF0RE_0RG0LG_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20223_10 : ~halts (TM_from_str "1RB1RE_0RC1LE_1LD1RA_0LA---_0LF0RG_0LB0RE_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20223_11 : ~halts (TM_from_str "1RB1RE_0RC1LE_1LD1RA_0LA0LF_0LD0RG_0RC1LD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20223_12 : ~halts (TM_from_str "1RB1RE_0RC1LE_1LD1RA_0LA0LF_0LD0RG_0RC1LD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20223_13 : ~halts (TM_from_str "1RB1RE_0RC1LE_1LD1RA_0LA0RB_0LF0RD_---0LG_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20223_14 : ~halts (TM_from_str "1RB1RE_0RC1LE_1LD1RA_0LA0RG_0LF0RD_0LB0RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
