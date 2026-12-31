(* SBC7_20260.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20260) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20260_00 : ~halts (TM_from_str "1RB1RE_1RC0RC_1LD1RF_1LE1RB_1RC0LE_---0RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=00101 d1a=- *)
Lemma sbc7_20260_01 : ~halts (TM_from_str "1RB1RE_1RC0RD_0LB1LC_1LE0RA_1LF1RG_1RE0LD_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1;1] [1] [0;0;1;1;1] [0;0;1;0;1] [1;1;1;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20260_02 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LB0RA_0RC1LE_0LF---_0RG0LC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20260_03 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LB0RA_0RC1LE_0LF---_0RG0LC_1LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20260_04 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LB0RA_0RC1LE_0LF---_0RG0LC_1RG1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_20260_05 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LB0RA_0RC1LE_0LF---_1LG0LC_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20260_06 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LB0RA_0RC1LE_0LF---_1LG0LC_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20260_07 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LB0RA_0RC1LE_0LF---_1LG0LC_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20260_08 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LB0RA_0RC1LE_0LF---_1LG0LF_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20260_09 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LB0RA_0RC1LE_0LF---_1RC0LG_1LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20260_10 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LB0RA_0RC1LE_0LF---_1RG0LC_1LG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20260_11 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LB0RA_0RC1LE_0LF0RF_1RG0LC_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20260_12 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LB0RA_0RG1LE_0LF---_1LB0LC_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20260_13 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LB0RA_0RG1LE_0LF---_1LB0LC_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20260_14 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LB0RA_0RG1LE_0LF---_1LB0LF_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
