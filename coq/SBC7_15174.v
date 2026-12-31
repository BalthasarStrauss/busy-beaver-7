(* SBC7_15174.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15174) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_15174_00 : ~halts (TM_from_str "1RB0RG_1LC0RC_0RD1LA_0LE1RE_1LF0RA_1RD0LC_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C A [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15174_01 : ~halts (TM_from_str "1RB0RG_1LC0RC_0RF0LD_1LE0LD_1RF1RA_0LE0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15174_02 : ~halts (TM_from_str "1RB0RG_1LC0RC_1LF1RD_0RF0RE_0LC---_1LA0RG_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15174_03 : ~halts (TM_from_str "1RB0RG_1LC0RC_1LG0LD_0LE0RA_1LF0LF_1RA0LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [0] [0;0] [0] [0;1;1;0] [1;1;1;0] [0;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15174_04 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RA0LD_0LE0LB_1RF1RB_0RA---_0LG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15174_05 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RA0LD_0LE1LF_1RF1RB_1LE0RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15174_06 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RE0LD_1LA1LG_1RB0RF_1RG---_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_15174_07 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RE0LD_1LB1RD_1RF0RE_0RD0RA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15174_08 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RE0LD_1LC0LD_0RF0RF_1RA0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15174_09 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RE0LD_1LC0LD_1LA0RF_1RA---_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15174_10 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RE0LD_1LC0LF_1RB1RA_0RA1RF_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15174_11 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RE0LD_1LC0LF_1RB1RA_0RE1RF_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15174_12 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RF0LD_1LE0LB_1RE0RF_1RB0LA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15174_13 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RF0LD_1LE0LD_1RE0RF_1RB0LA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15174_14 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RG0LD_1LE0LB_1RF0LD_---0RA_1RB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
