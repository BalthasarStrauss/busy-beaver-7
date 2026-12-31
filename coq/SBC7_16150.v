(* SBC7_16150.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16150) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16150_00 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RF_0RA0RB_0LA0RB_1RD---_1RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16150_01 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RF_0RA0RB_0LA0RF_1RD0LF_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16150_02 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RF_0RA0RB_0LA1RF_1RD0RA_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16150_03 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RF_0RA1RA_0LA0RB_0RE1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16150_04 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RF_1LA1RB_0LA---_0RB0LC_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16150_05 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RG_0LA---_0RF0RB_1RB0LB_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16150_06 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RG_0LA---_0RF0RB_1RB1LD_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16150_07 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD1RG_0RA0RB_0LF---_1RB1LD_1RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16150_08 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD0LA_1LA0RC_0LF0LG_---1RG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD0RA_1RA0LC_0RF0RG_---1LG_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16150_09 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD0LA_1LA0RC_1LF0LG_---0LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD0RA_1RA0LC_1RF0RG_---0RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16150_10 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD0LA_1LA0RC_1LF0LG_---1RA_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD0RA_1RA0LC_1RF0RG_---1LA_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16150_11 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD0RA_1RE0LC_1LF0LB_0RF1LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD0LA_1LE0RC_1RF0RB_0LF1RA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16150_12 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD0RA_1RE0LC_1LF0LB_1RB1LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD0LA_1LE0RC_1RF0RB_1LB1RA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16150_13 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD0RA_1RE0LC_1LF1LB_0RD1LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD0LA_1LE0RC_1RF1RB_0LD1RA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16150_14 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD0RA_1RE0LC_1LF1LB_0RF1LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD0LA_1LE0RC_1RF1RB_0LF1RA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.
