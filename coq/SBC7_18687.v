(* SBC7_18687.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18687) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18687_00 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RG_1LB1RA_0LA0LF_1RF1LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A G [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18687_01 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RG_1LB1RA_0LA1LD_1RD1LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_18687_02 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RG_1LB1RA_0LA1LD_1RD1LB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D C [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18687_03 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RG_1LB1RA_0LA1LD_1RF1LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A G [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18687_04 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RG_1LB1RA_0LA1RE_1RD1LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_18687_05 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RG_1LB1RA_0LA1RE_1RD1LB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D C [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18687_06 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0RG_1LB1RA_0LA1RE_1RF1LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A G [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18687_07 : ~halts (TM_from_str "1RB0LF_0RC0LF_1LD1RB_0LE0RA_1RB1LC_0LG0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RF_1RD1LB_0RE0LA_1LB1RC_0RG0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18687_08 : ~halts (TM_from_str "1RB0LF_0RC0LF_1LD1RB_0LE0RA_1RB1LC_0LG0RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0RF_1RD1LB_0RE0LA_1LB1RC_0RG0LE_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18687_09 : ~halts (TM_from_str "1RB0LF_0RC0LG_0LD1RA_1LE---_0LA0LA_0RB1RG_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18687_10 : ~halts (TM_from_str "1RB0LF_0RC0LG_0LD1RA_1LE---_0LA0LA_0RB1RG_1RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18687_11 : ~halts (TM_from_str "1RB0LF_0RC0LG_0LD1RA_1LE---_0LA0RA_0RB1RG_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18687_12 : ~halts (TM_from_str "1RB0LF_0RC0LG_0LD1RA_1LE---_0LA1RA_0RB1RG_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18687_13 : ~halts (TM_from_str "1RB0LF_0RC0LG_0LD1RA_1LE---_0LA1RE_0RB1RG_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18687_14 : ~halts (TM_from_str "1RB0LF_0RC0LG_0LD1RA_1LE---_0RB0LA_0RB1RG_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
