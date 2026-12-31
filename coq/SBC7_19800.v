(* SBC7_19800.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19800) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19800_00 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD1RG_0LF1RE_0LB0RC_0LA0RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RD_1RD1LG_0RF1LE_0RB0LC_0RA0LD_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F B [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19800_01 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LD1RG_0LF1RE_0LB0RC_1RD0LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0RD_1RD1LG_0RF1LE_0RB0LC_1LD0RA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F B [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19800_02 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD0RE_1LB0LD_1RF0RC_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19800_03 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD0RE_1LB0LD_1RF0RE_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B G E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19800_04 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD0RG_1LE0RB_1RF0LE_0LA0RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19800_05 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD1LG_1LE0RB_1RF0LE_0LA0RC_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19800_06 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD1RC_1LE0RB_0LA0LF_---0LG_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19800_07 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD1RC_1LE0RB_0LA0LF_---0LG_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19800_08 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD1RC_1LE0RB_0LA0LF_---1LG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19800_09 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD1RC_1LE0RB_0LA0LF_---1LG_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19800_10 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD1RC_1LE0RB_0LA0LF_---1LG_1RG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19800_11 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD1RC_1LE0RB_1LB0LF_---1LG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19800_12 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD1RC_1LE0RB_1LB0LF_---1LG_1RG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19800_13 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD1RC_1LE0RB_1RF0LF_---1LG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19800_14 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD1RC_1LE0RB_1RF0LF_---1LG_1RG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.
