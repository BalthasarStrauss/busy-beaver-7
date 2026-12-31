(* SBC7_18432.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18432) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18432_00 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RA_0LG0LE_---1LF_1RF0LG_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18432_01 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RA_1LA0LE_---1LF_0RA0LG_0RD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18432_02 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RA_1LA0LE_---1LF_0RA0LG_0RG1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18432_03 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RA_1LA0LE_---1LF_0RA0LG_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18432_04 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RA_1LA0LE_---1LF_0RA1LG_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18432_05 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RA_1LA0LE_---1LF_0RA1LG_1LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18432_06 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RA_1LA0LE_---1LF_0RA1LG_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18432_07 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RA_1LA0LE_---1LF_0RA1LG_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18432_08 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RA_1LA0LE_---1LF_1RF0LG_0RD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18432_09 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RA_1LA0LE_---1LF_1RF0LG_0RG1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18432_10 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RA_1LA0LE_---1LF_1RF0LG_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18432_11 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RA_1LG0LE_---1LF_0RA1LG_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18432_12 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RA_1LG0LE_---1LF_0RA1LG_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18432_13 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RA_1RE0LE_---1LF_0RA0LG_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18432_14 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RA_1RE0LE_---1LF_0RA1LG_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.
