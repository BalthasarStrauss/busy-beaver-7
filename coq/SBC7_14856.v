(* SBC7_14856.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14856) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14856_00 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD1LA_0LA0RB_0LF---_1LC---_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD1RA_0RA0LB_0RF---_1RC---_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14856_01 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD1LA_0LA0RB_0LF---_1LC0LD_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD1RA_0RA0LB_0RF---_1RC0RD_1LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14856_02 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD1LA_0LA0RB_0LF---_1LC0RA_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD1RA_0RA0LB_0RF---_1RC0LA_0RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14856_03 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD1LA_0LA0RB_0LF---_1LC0RE_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD1RA_0RA0LB_0RF---_1RC0LE_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14856_04 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD1LA_0LA0RB_0LF---_1LC1LC_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD1RA_0RA0LB_0RF---_1RC1RC_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14856_05 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD1LA_0LA0RB_0LF---_1RE1LC_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD1RA_0RA0LB_0RF---_1LE1RC_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14856_06 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD1LA_0LA1RF_0LF---_1LC0LB_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD1RA_0RA1LF_0RF---_1RC0RB_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14856_07 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD1RA_0LA0LF_1LF---_0RF0LC_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14856_08 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD1RA_0LA0RF_0LF---_0LB0RB_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14856_09 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD1RA_0LA0RF_0LF---_0LB0RG_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14856_10 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD1RA_0LA0RF_0LF---_1LD0LC_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14856_11 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD1RA_0LA0RF_0LF---_1LD0LF_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14856_12 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD1RA_0LA0RF_0LF---_1RC0LC_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14856_13 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD1RA_0LA0RF_1LF---_0RB0LC_1RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14856_14 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD1RA_0LA0RF_1LF---_0RB1LF_1LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
