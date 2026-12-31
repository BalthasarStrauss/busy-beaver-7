(* SBC7_20101.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20101) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20101_00 : ~halts (TM_from_str "1RB1RC_1LA0RD_0LE1RD_0RE0LF_1LB0RA_1RC1LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20101_01 : ~halts (TM_from_str "1RB1RC_1LA0RD_0LF1RD_0RE0LF_1LB0RC_0RA1LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D E B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20101_02 : ~halts (TM_from_str "1RB1RC_1LA0RD_0RB1LD_1RF0LE_1LA0LG_1RB0RC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20101_03 : ~halts (TM_from_str "1RB1RC_1LA0RD_0RF1RD_0RE0LF_1LB0LC_0RA1LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D E B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20101_04 : ~halts (TM_from_str "1RB1RC_1LA0RD_0RG1LD_1RF0LE_1LA0LB_1RB0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20101_05 : ~halts (TM_from_str "1RB1RC_1LA0RD_1LA1LD_1RF0LE_1LA0LC_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20101_06 : ~halts (TM_from_str "1RB1RC_1LA0RD_1LA1RD_0RE0LF_1LC0RA_0RA1LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20101_07 : ~halts (TM_from_str "1RB1RC_1LA0RD_1LB1RD_0RE0LF_1LB1LF_0RA1LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D E B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20101_08 : ~halts (TM_from_str "1RB1RC_1LA0RD_1LB1RD_0RE0LF_1LB1RC_0RA1LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20101_09 : ~halts (TM_from_str "1RB1RC_1LA0RD_1LD0RD_1RE0LF_1RC0RG_0LA0LF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_20101_10 : ~halts (TM_from_str "1RB1RC_1LA0RD_1LE1LD_1LG0RA_1RE0LF_0LC1RA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D C [0] [0] [0;1;0;1] [0] [1;0;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20101_11 : ~halts (TM_from_str "1RB1RC_1LA0RD_1LF0RD_1RE0LC_1RC0RG_0LA0LF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20101_12 : ~halts (TM_from_str "1RB1RC_1LA0RD_1LF0RD_1RE0LF_1RC0RG_0LA0LF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20101_13 : ~halts (TM_from_str "1RB1RC_1LA0RD_1RB1RD_0RE0LF_1LB0RA_0RC1LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20101_14 : ~halts (TM_from_str "1RB1RC_1LA0RD_1RB1RD_0RE0LF_1LB0RC_0RA1LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.
