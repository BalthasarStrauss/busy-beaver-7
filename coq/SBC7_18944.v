(* SBC7_18944.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18944) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18944_00 : ~halts (TM_from_str "1RB0RD_0LC1LD_1LE0RD_1LB1RG_1RF0LC_---1RA_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18944_01 : ~halts (TM_from_str "1RB0RD_0LC1LD_1LE0RD_1LB1RG_1RF0LC_---1RA_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18944_02 : ~halts (TM_from_str "1RB0RD_0LC1LD_1LE0RD_1LB1RG_1RF0LC_---1RA_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18944_03 : ~halts (TM_from_str "1RB0RD_0LC1LF_0RD1RD_0RE---_1LF1RG_0LG0RA_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18944_04 : ~halts (TM_from_str "1RB0RD_0LC1LF_1RD0LD_0RE0RF_1LB1RC_0LE1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18944_05 : ~halts (TM_from_str "1RB0RD_0LC1LF_1RD0LD_0RE1RG_1LF1RC_0LC0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18944_06 : ~halts (TM_from_str "1RB0RD_0LC1LG_1RD0LD_0RE0RF_1LB1RC_0LE0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18944_07 : ~halts (TM_from_str "1RB0RD_0LC1LG_1RD0LD_0RE1LB_1LB1RF_0RB1RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18944_08 : ~halts (TM_from_str "1RB0RD_0LC1LG_1RD0LD_0RE1RF_1LB1RC_0LB---_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18944_09 : ~halts (TM_from_str "1RB0RD_0LC1LG_1RE0LD_1LB1RF_1RD1LA_1RG---_1LC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G G E [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_18944_10 : ~halts (TM_from_str "1RB0RD_0LC1RB_1RF1LA_0RF0LE_1LB1RD_1RG---_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F D [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18944_11 : ~halts (TM_from_str "1RB0RD_0LC1RD_1LF0RD_0RE0RG_1LB1RA_0RE0LF_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18944_12 : ~halts (TM_from_str "1RB0RD_0LC1RE_1LD1RC_0LE0LC_0RA0RF_1RG---_0LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18944_13 : ~halts (TM_from_str "1RB0RD_0LC1RE_1LD1RC_0LE0LC_0RA0RF_1RG---_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18944_14 : ~halts (TM_from_str "1RB0RD_0LC1RE_1LD1RC_0LE0LC_0RA0RF_1RG---_0RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
