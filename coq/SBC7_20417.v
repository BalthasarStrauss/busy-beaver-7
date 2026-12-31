(* SBC7_20417.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20417) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20417_00 : ~halts (TM_from_str "1RB1RG_1RC0RD_0LC1LB_1RF0LE_1LD0LA_1RE1RA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20417_01 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB0RA_0RC1LE_0LF---_1LB0LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20417_02 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB0RA_0RC1LE_0LF---_1LB0LC_0LG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20417_03 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB0RA_0RC1LE_0LF---_1LB0LF_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20417_04 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB0RA_0RC1LE_0LF---_1LB0LF_0LG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20417_05 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB0RA_0RC1LE_0LF---_1LB0LF_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20417_06 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB0RA_0RC1LE_0LF0LC_1LB0LC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20417_07 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB0RA_0RC1LE_0LF0LF_1LB0LC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20417_08 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB0RA_0RC1LE_0LF1RE_1LB0LC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20417_09 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB0RA_0RC1LE_0LF1RE_1LB0LF_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20417_10 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LB0RA_0RC1LE_0LF1RE_1LB0LF_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20417_11 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD0RA_0RC1LE_---1RF_1LG0LF_1RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20417_12 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD0RA_0RC1LE_1RC0LF_1LE0LF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A D [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20417_13 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD0RA_0RC1LE_1RC0LF_1LE1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20417_14 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD0RA_0RC1LE_1RF0LE_0LD0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
