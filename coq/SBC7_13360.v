(* SBC7_13360.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13360) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13360_00 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0RE_1RD1RE_1RF1LG_1RC1RB_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13360_01 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0RF_1LE0LG_1RE1RC_0RD0RB_1RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=101 d1=100 d1a=- *)
Lemma sbc7_13360_02 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0RF_1LE0RG_1LF1LC_1RG0RA_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [1] [1] [1] [1] [1;0;1] [1;0;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13360_03 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0RG_0LE0LF_1RF1LC_0RC1LA_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_1RD0LG_0RE0RF_1LF1RC_0LC1RA_0RE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13360_04 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0RG_1LE0LB_1RF0RG_1LA0RE_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_1RD0LG_1RE0RB_1LF0LG_1RA0LE_1LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13360_05 : ~halts (TM_from_str "1RB0LC_0LA---_1LD0RG_1LE1RC_1RF0LF_0RG1RD_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G C [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13360_06 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LC_0LE0RC_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13360_07 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LD_1LE0LB_1RF0RG_1LA0RE_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_1RD1RD_1RE0RB_1LF0LG_1RA0LE_1LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13360_08 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LD_1LE0LB_1RF0RG_1LA0RE_1RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_1RD1RD_1RE0RB_1LF0LG_1RA0LE_1LF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13360_09 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LD_1LE0LB_1RF1RG_1LA0RE_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_1RD1RD_1RE0RB_1LF1LG_1RA0LE_0RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13360_10 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LD_1LE0LB_1RF1RG_1LE0RE_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_1RD1RD_1RE0RB_1LF1LG_1RE0LE_0RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13360_11 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LD_1LE0LC_1RF0RC_0RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13360_12 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LD_1LE0LC_1RF0RC_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13360_13 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LE_0RC0LB_1LF0RF_1RE1RG_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_1RD1RE_0LC0RB_1RF0LF_1LE1LG_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C B [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13360_14 : ~halts (TM_from_str "1RB0LC_0LA---_1LD1LE_1RA0RF_1RD0RG_1RE0LC_0RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
