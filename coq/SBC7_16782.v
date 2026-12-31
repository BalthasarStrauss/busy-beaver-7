(* SBC7_16782.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16782) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16782_00 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_1LC1LE_1LG0RF_0RC1LF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16782_01 : ~halts (TM_from_str "1RB1RC_1LC0RG_0LF0LD_0LE1LC_1RA---_1RE1RA_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_16782_02 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RA0LD_0LE0LF_1LF---_1RG0LC_1LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A C [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_16782_03 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RA0LD_0LE0RC_1LF---_1RD0LC_1LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A C [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_16782_04 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RA0LD_0LE0RC_1LF---_1RG0LC_1LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A C [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16782_05 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RD0RD_0RB0LE_1LF1LA_0RE0LA_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16782_06 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RD0RD_0RB0LE_1LF1LA_1RB0LA_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16782_07 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RE0LD_1LC1LB_0LF1LF_1RA---_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16782_08 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RE0LD_1LC1LB_0LF1LF_1RA---_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16782_09 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RE1LD_0LB1RE_1RF0LC_1RA0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_16782_10 : ~halts (TM_from_str "1RB1RC_1LC0RG_1LE0RD_1RE0LC_0RA0LF_0LB---_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [0] [0] [0] [1;0;1;0] [0;0;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_16782_11 : ~halts (TM_from_str "1RB1RC_1LC0RG_1LE0RD_1RE0LC_0RA0LF_0LB---_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [0] [0] [0] [1;0;1;0] [0;0;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_16782_12 : ~halts (TM_from_str "1RB1RC_1LC0RG_1LE0RD_1RG0LC_0RA0LF_0LB---_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [0] [0] [0] [1;0;1;0] [0;0;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_16782_13 : ~halts (TM_from_str "1RB1RC_1LC0RG_1LE1RD_1LB0LA_0RA0LF_0LB---_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [0] [0] [0] [1;0;1;0] [0;0;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_16782_14 : ~halts (TM_from_str "1RB1RC_1LC0RG_1LE1RD_1LB1LE_0RA0LF_0LB---_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [0] [0] [0] [1;0;1;0] [0;0;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.
