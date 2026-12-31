(* SBC7_14699.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14699) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14699_00 : ~halts (TM_from_str "1RB0RC_1RC0LE_1LD0RG_0RF0LE_0LF1LE_1RF1RA_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14699_01 : ~halts (TM_from_str "1RB0RC_1RC0LE_1LD0RG_0RF0LE_0LF1LE_1RF1RA_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14699_02 : ~halts (TM_from_str "1RB0RC_1RC0LE_1LD0RG_0RG0LE_0LF1LE_1RF1RA_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14699_03 : ~halts (TM_from_str "1RB0RC_1RC0LE_1LD1LF_0LE0RA_1LF---_1RG0LG_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RE_1RD1RF_0RE0LA_1RF---_1LG0RG_0RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14699_04 : ~halts (TM_from_str "1RB0RC_1RC0LE_1LD1RG_0RF0LE_0LF1LE_1RF1RA_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14699_05 : ~halts (TM_from_str "1RB0RC_1RC0LE_1RD1LG_1LB0LG_1RC0LF_1RD0LC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14699_06 : ~halts (TM_from_str "1RB0RC_1RC0LE_1RD1LG_1LB0LG_1RF0LF_1RD0LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14699_07 : ~halts (TM_from_str "1RB0RC_1RC0LF_0RD---_1LE1RG_0LB0LB_1RD0LE_0RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14699_08 : ~halts (TM_from_str "1RB0RC_1RC0LF_0RD---_1LE1RG_0LB0LD_0RD0LE_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14699_09 : ~halts (TM_from_str "1RB0RC_1RC0LF_0RD---_1LE1RG_0LB0LE_0RD0LE_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14699_10 : ~halts (TM_from_str "1RB0RC_1RC0LF_0RD---_1LE1RG_0LB1LA_0RD0LE_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14699_11 : ~halts (TM_from_str "1RB0RC_1RC0LF_0RD---_1LE1RG_0LB1LA_0RD0LE_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14699_12 : ~halts (TM_from_str "1RB0RC_1RC0LF_0RD0LG_1LE1RB_0LB0RA_0RD1RE_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14699_13 : ~halts (TM_from_str "1RB0RC_1RC0LF_0RD0RA_1LE0RG_0LB---_0RD0LE_1LB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14699_14 : ~halts (TM_from_str "1RB0RC_1RC0LF_0RD0RG_1LE1RB_0LB0RA_0RD1LE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
