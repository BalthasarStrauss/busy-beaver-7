(* SBC7_18806.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18806) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_18806_00 : ~halts (TM_from_str "1RB0RA_0RC0LB_1LD1RF_1LE0LF_1RA0RF_0RD1LG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A C [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_18806_01 : ~halts (TM_from_str "1RB0RA_0RC0LB_1LD1RG_1LE0LG_1RA0LF_1RA0RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A C [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_18806_02 : ~halts (TM_from_str "1RB0RA_0RC0LB_1LD1RG_1LE0LG_1RA0LF_1RA0RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A C [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_18806_03 : ~halts (TM_from_str "1RB0RA_0RC0LB_1LD1RG_1LE0LG_1RA0LF_1RA0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A C [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_18806_04 : ~halts (TM_from_str "1RB0RA_0RC0LB_1LD1RG_1LE1LE_1RA0LF_1RA0RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A C [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_18806_05 : ~halts (TM_from_str "1RB0RA_0RC0LB_1LD1RG_1LE1LE_1RA0LF_1RA0RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A C [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_18806_06 : ~halts (TM_from_str "1RB0RA_0RC0LB_1LD1RG_1LE1LF_0RD0LF_1RA0RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A C [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_18806_07 : ~halts (TM_from_str "1RB0RA_0RC0LB_1LD1RG_1LE1LF_0RD0LF_1RA0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A C [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_18806_08 : ~halts (TM_from_str "1RB0RA_0RC0LB_1LD1RG_1LE1LF_1RA0LF_1RA0RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A C [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_18806_09 : ~halts (TM_from_str "1RB0RA_0RC0LB_1LD1RG_1LE1LF_1RA0LF_1RA0RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A C [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18806_10 : ~halts (TM_from_str "1RB0RA_0RC0LC_1LD1RG_0LE1RA_---1LF_0LG0RB_1RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=1100 d1a=- *)
Lemma sbc7_18806_11 : ~halts (TM_from_str "1RB0RA_0RC0LF_0LD0RA_1LE1LB_1RC0RF_1LC1RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C B [0] [1] [1;0] [1] [1;1;0;1] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_18806_12 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LD0RD_1LE1RG_1RG0LF_0RA0LC_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A D [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_18806_13 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LD1RG_1LE1RF_1RF0LF_0RA0LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18806_14 : ~halts (TM_from_str "1RB0RA_0RC0RB_0LD0RG_1RE---_1LF0LC_1RA0LE_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
