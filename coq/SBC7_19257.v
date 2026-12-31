(* SBC7_19257.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19257) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_19257_00 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LD0LC_1RE1LF_0RA0LE_0LE1RE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G D [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19257_01 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LD0LD_1RE0LF_0RB1LA_0RB0LA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19257_02 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LD0LD_1RE0LF_0RB1LA_1RB0LA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19257_03 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LD1LC_1RE0LE_0RB1LF_0RC0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19257_04 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LF0LD_1RA0LE_0RB1RC_1RE1LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19257_05 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LF0LD_1RA0LE_0RB1RC_1RG1LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_19257_06 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LF0RB_0RE0RC_0RB1RA_1LA1RF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19257_07 : ~halts (TM_from_str "1RB0RG_1LC1RD_0RD0LD_1RE0LF_0RB1LA_1RB0LA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19257_08 : ~halts (TM_from_str "1RB0RG_1LC1RD_0RF0LD_1RE0LF_0RB1LA_1RB0LA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19257_09 : ~halts (TM_from_str "1RB0RG_1LC1RD_1RD0LB_0RE0RA_0RF1LG_1RA0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19257_10 : ~halts (TM_from_str "1RB0RG_1LC1RD_1RD0LB_1LC1RE_1LD1RF_0RC0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19257_11 : ~halts (TM_from_str "1RB0RG_1LC1RD_1RD0LB_1LC1RE_1RF1RF_0RC0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_19257_12 : ~halts (TM_from_str "1RB0RG_1LC1RD_1RE1RD_1RF1LE_0LF0LC_0RA0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_19257_13 : ~halts (TM_from_str "1RB0RG_1LC1RD_1RE1RD_1RF1LE_0LF0LC_0RA0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_19257_14 : ~halts (TM_from_str "1RB0RG_1LC1RD_1RF0LD_1RA0LE_1LD0RF_0LB0RD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.
