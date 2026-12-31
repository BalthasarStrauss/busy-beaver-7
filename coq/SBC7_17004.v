(* SBC7_17004.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17004) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17004_00 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD1LA_0LA0RB_0LF---_---1LC_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD1RA_0RA0LB_0RF---_---1RC_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17004_01 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD1LA_0LA0RB_0LF---_0LA1LC_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD1RA_0RA0LB_0RF---_0RA1RC_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17004_02 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD1LA_0LA0RB_0LF---_0LD1LC_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD1RA_0RA0LB_0RF---_0RD1RC_0LE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17004_03 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD1LA_0LA0RB_0LF---_0LG1LC_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD1RA_0RA0LB_0RF---_0RG1RC_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17004_04 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD1LA_0LA0RB_0LF---_0RA1LC_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD1RA_0RA0LB_0RF---_0LA1RC_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17004_05 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD1LA_0LA0RB_0LF---_0RD1LC_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD1RA_0RA0LB_0RF---_0LD1RC_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17004_06 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD1LA_0LA0RB_0LF---_1LC1LC_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD1RA_0RA0LB_0RF---_1RC1RC_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17004_07 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD1LA_0LA0RB_0LF---_1LG1LC_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD1RA_0RA0LB_0RF---_1RG1RC_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17004_08 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD1LA_0LA0RB_0LF---_1RB1LC_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD1RA_0RA0LB_0RF---_1LB1RC_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17004_09 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD1LA_0LA0RB_0LF---_1RB1LC_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD1RA_0RA0LB_0RF---_1LB1RC_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17004_10 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD1LA_0LA0RB_0LF---_1RB1LC_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD1RA_0RA0LB_0RF---_1LB1RC_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17004_11 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD1LA_0LA0RB_0LF---_1RE1LC_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD1RA_0RA0LB_0RF---_1LE1RC_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17004_12 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD1LA_0LA0RE_0LF0LG_---1LC_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD1RA_0RA0LE_0RF0RG_---1RC_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17004_13 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD1LA_0LA1RC_0LF0LE_0LG1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD1RA_0RA1LC_0RF0RE_0RG1RC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17004_14 : ~halts (TM_from_str "1RB1RE_0RC0LG_1LD1LA_0LA1RD_0LF0LE_0LG1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RG_1RD1RA_0RA1LD_0RF0RE_0RG1RC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.
