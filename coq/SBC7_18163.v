(* SBC7_18163.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18163) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_18163_00 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RE0RD_0RC---_1LA1RA_0LF0LG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E E C [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18163_01 : ~halts (TM_from_str "1RB0LE_0LC1RC_0RA1RD_1LE---_0RC0LF_0LG1RE_1RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18163_02 : ~halts (TM_from_str "1RB0LE_0LC1RE_1RD1LB_0RA0RD_0RF1LE_1RC0RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_18163_03 : ~halts (TM_from_str "1RB0LE_0LC1RF_0RA1LD_1LC0RB_1LB1LD_0RD1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18163_04 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RB_0LE1LB_1LA1RE_0RG0RC_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18163_05 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RB_0LE1LB_1LA1RE_1RG0RC_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18163_06 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RB_1LA1LB_1LA0RB_0RG0RC_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18163_07 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RB_1LA1LB_1LA1RB_1RG0RC_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18163_08 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RB_1LA1LB_1LA1RD_1RG0RC_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18163_09 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RB_1LA1LB_1LA1RD_1RG0RC_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18163_10 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RB_1LA1LB_1LA1RD_1RG0RC_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18163_11 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD0RB_1LA1LB_1LA1RE_0RG0RC_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18163_12 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RB_1RE0LA_0RF0LE_1LC1LG_0RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18163_13 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RB_1RE0LA_0RF0LE_1LC1RG_1RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18163_14 : ~halts (TM_from_str "1RB0LE_0RC---_0LD0RB_1RE0LA_0RF0LE_1LG1RA_0RG1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
