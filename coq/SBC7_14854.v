(* SBC7_14854.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14854) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14854_00 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RG_0LA0RB_0LF---_1LD1RD_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14854_01 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RG_0LA0RB_1LA---_0RC0LF_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14854_02 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RG_0LA0RB_1LA---_1RD1LD_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14854_03 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RG_0LA0RB_1LF0LC_0RE---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14854_04 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RG_0LA0RB_1RE1LB_1LD---_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14854_05 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RG_0LA0RB_1RE1LB_1LD---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14854_06 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RG_0LA0RB_1RF---_1LD1LB_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14854_07 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RG_0LA0RF_1LA---_0RC0LF_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14854_08 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RG_1RE1RE_1RA1LB_1RD1LF_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14854_09 : ~halts (TM_from_str "1RB0RE_0RC0LF_1RD1RB_1LE0RG_0RD0LF_1LC0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14854_10 : ~halts (TM_from_str "1RB0RE_0RC0LF_1RD1RE_1LE0RG_0RD0LF_1LC0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14854_11 : ~halts (TM_from_str "1RB0RE_0RC0LG_0LD0RF_1RE0LF_1LA1LF_0LA1LB_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_0RD0LF_1LE0RF_1RA1RF_0RA1RB_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14854_12 : ~halts (TM_from_str "1RB0RE_0RC0LG_0LD1RA_1RE0LB_1LF---_0RB0LA_0LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14854_13 : ~halts (TM_from_str "1RB0RE_0RC0LG_0LD1RA_1RE0LD_1LF---_0RB0LA_0LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14854_14 : ~halts (TM_from_str "1RB0RE_0RC0LG_0LD1RA_1RE0LD_1LF---_0RB0LA_1RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
