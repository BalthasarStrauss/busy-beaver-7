(* SBC7_19155.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19155) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19155_00 : ~halts (TM_from_str "1RB0RF_1RC0LB_1LD0RA_---0LE_1RF0LB_0RG1LC_0LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19155_01 : ~halts (TM_from_str "1RB0RF_1RC0LB_1LD1RA_1LB1RE_---0RC_1RG0RE_0LC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19155_02 : ~halts (TM_from_str "1RB0RF_1RC0LB_1LD1RA_1LB1RE_---0RC_1RG0RE_0LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19155_03 : ~halts (TM_from_str "1RB0RF_1RC0LB_1LD1RA_1LB1RE_---0RC_1RG0RE_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19155_04 : ~halts (TM_from_str "1RB0RF_1RC0LB_1LD1RA_1LB1RE_---0RC_1RG0RE_1RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19155_05 : ~halts (TM_from_str "1RB0RF_1RC0LB_1LD1RE_0LE0LE_1RF0LB_0RC1LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_19155_06 : ~halts (TM_from_str "1RB0RF_1RC0LC_0LD0LA_1LE1LB_1RF---_0RG0RA_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C G [0] [1] [1;0] [1] [0;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19155_07 : ~halts (TM_from_str "1RB0RF_1RC0LC_0LD0RA_1LE1RD_1RF0LA_0LC1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19155_08 : ~halts (TM_from_str "1RB0RF_1RC0LC_0LD0RA_1LE1RD_1RG0LA_0LC---_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19155_09 : ~halts (TM_from_str "1RB0RF_1RC0LC_0LD0RA_1LE1RD_1RG0LA_0LC---_1RB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19155_10 : ~halts (TM_from_str "1RB0RF_1RC0LC_0LD0RA_1LE1RD_1RG0LA_0LC---_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19155_11 : ~halts (TM_from_str "1RB0RF_1RC0LC_0LD0RA_1LE1RD_1RG0LA_0LG---_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19155_12 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD0LF_1LE1RB_0LB0RA_0RD1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19155_13 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD0RF_1LE1RB_0LB1LG_0LD0RC_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19155_14 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD1LE_1LE0LF_0LB0RA_0RG---_1RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
