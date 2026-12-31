(* SBC7_19273.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19273) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19273_00 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD1LE_1LE1RB_0LB0RA_0RD0LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19273_01 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD1LE_1LE1RB_0LB0RA_0RD0LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19273_02 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD1LE_1LE1RB_0LB0RA_0RD0LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19273_03 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD0RE_0LE---_1RA0LF_1LB1RF_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19273_04 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD0RF_1LE0RB_1LC0LE_0RA0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19273_05 : ~halts (TM_from_str "1RB0RG_1RC0LG_0RD1LB_1LE1RC_0LF0LA_---1LB_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RG_0LD1RB_1RE1LC_0RF0RA_---1RB_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19273_06 : ~halts (TM_from_str "1RB0RG_1RC0LG_0RD1LB_1LE1RC_0LF1RC_---1LB_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RG_0LD1RB_1RE1LC_0RF1LC_---1RB_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_19273_07 : ~halts (TM_from_str "1RB0RG_1RC0LG_1LD0RA_1LG0LE_---1RF_1LG1LC_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RG_1RD0LA_1RG0RE_---1LF_1RG1RC_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [1] [0] [1;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19273_08 : ~halts (TM_from_str "1RB0RG_1RC0LG_1RD0LD_0RE1LF_1LF0LG_0LC0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19273_09 : ~halts (TM_from_str "1RB0RG_1RC0RA_0LD---_1RG0LE_0RF0LE_1LC1RD_0RF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19273_10 : ~halts (TM_from_str "1RB0RG_1RC0RA_0LD0RE_1RG1LC_---0LF_1LC1RD_0RF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19273_11 : ~halts (TM_from_str "1RB0RG_1RC0RA_0RD0LF_0RE0LE_1LC---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19273_12 : ~halts (TM_from_str "1RB0RG_1RC0RA_0RD0RA_0LE---_1LF1RE_1RG0LE_0LF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19273_13 : ~halts (TM_from_str "1RB0RG_1RC0RA_0RD0RE_0LE1LA_0LF---_0LA0RG_1LE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19273_14 : ~halts (TM_from_str "1RB0RG_1RC0RA_0RD0RE_0LE1LA_0LF---_0LA1RF_1LE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
