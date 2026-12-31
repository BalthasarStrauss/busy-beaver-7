(* SBC7_13240.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13240) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13240_00 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RA_0LE0RG_1RB0LB_0LE0RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13240_01 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RA_0LE0RG_1RB0LB_0RA0RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13240_02 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RA_0LE0RG_1RB0LB_0RE0RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13240_03 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RA_0LE0RG_1RB1RF_0LA0RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13240_04 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RA_0LE0RG_1RG1RF_0LA0RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13240_05 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RA_0RE0RG_0RC1LF_0LA0RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13240_06 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RB_1LE---_1RF1RA_0LG0RC_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RF_1RD1LB_1RE---_1LF1LA_0RG0LC_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13240_07 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RE_0LA---_0RF1RD_0LG0RB_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13240_08 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RE_0LA---_0RF1RD_0LG0RB_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13240_09 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RE_0LA---_0RF1RD_0LG0RB_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13240_10 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RE_0LA---_0RF1RD_0RG0RB_0LD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13240_11 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RE_0LA---_1RB1RD_0LA0RG_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13240_12 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RE_0LA---_1RB1RD_0RE0RG_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13240_13 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RE_0LA0LF_0RF0LD_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13240_14 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RE_0LA0RB_0LF1RD_0RE1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
