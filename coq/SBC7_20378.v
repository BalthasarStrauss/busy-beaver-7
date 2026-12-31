(* SBC7_20378.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20378) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_20378_00 : ~halts (TM_from_str "1RB1RG_0RC1LG_1RD0RB_1LE1RA_---0LF_0LA1LE_0LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B A [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20378_01 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_0LE1LA_1RC0LF_0LB0RC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_20378_02 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD1RA_0LD0LE_1LF0LB_1RC0RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_20378_03 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD1RA_0LE1RC_1RF0LF_1RC0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20378_04 : ~halts (TM_from_str "1RB1RG_0RC1RC_0LD0RA_1LE0RB_1RC1LF_0RF0LD_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20378_05 : ~halts (TM_from_str "1RB1RG_0RC1RC_0LD0RA_1RE0RB_1LF0LC_1RC0LE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20378_06 : ~halts (TM_from_str "1RB1RG_0RC1RC_0RD0RB_0RE0LE_1LF0RA_0LE1LA_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20378_07 : ~halts (TM_from_str "1RB1RG_0RC1RC_0RD0RB_0RE0LE_1LF1RA_0LE1LA_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20378_08 : ~halts (TM_from_str "1RB1RG_0RC1RC_0RD0RB_0RE0LG_0LF---_1LC1LA_1LF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20378_09 : ~halts (TM_from_str "1RB1RG_0RC1RC_0RD0RB_0RE0LG_0LF---_1LC1LA_1LF1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_20378_10 : ~halts (TM_from_str "1RB1RG_0RC1RC_1LB0LD_1LE0LD_1RF1LC_1RA0RF_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20378_11 : ~halts (TM_from_str "1RB1RG_0RC1RD_0LD1RE_1LE0RA_1RF0LB_---1RA_0LB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20378_12 : ~halts (TM_from_str "1RB1RG_0RC1RD_0LD1RE_1LE0RA_1RF0LB_---1RA_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20378_13 : ~halts (TM_from_str "1RB1RG_0RC1RD_0LD1RE_1LE0RA_1RF0LB_---1RA_1LC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20378_14 : ~halts (TM_from_str "1RB1RG_0RC1RD_0LD1RE_1LE0RA_1RF0LB_---1RA_1LE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
