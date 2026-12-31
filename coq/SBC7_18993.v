(* SBC7_18993.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18993) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18993_00 : ~halts (TM_from_str "1RB0RE_0LC1LE_1RD1RC_1RE---_1RF0LB_0LG1RG_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18993_01 : ~halts (TM_from_str "1RB0RE_0LC1LF_1LF1RD_1RE0LE_0RC1RG_0LD0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18993_02 : ~halts (TM_from_str "1RB0RE_0LC1LG_1LF0RD_0LE1RA_1LB---_0RD0RG_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_18993_03 : ~halts (TM_from_str "1RB0RE_0LC1RA_0LD1LC_1LA0LA_1RG0RF_---0RB_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18993_04 : ~halts (TM_from_str "1RB0RE_0LC1RA_0LD1LC_1RA0LA_1RF0RB_0RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18993_05 : ~halts (TM_from_str "1RB0RE_0LC1RA_0LD1LC_1RA0LA_1RG1RF_---1LG_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18993_06 : ~halts (TM_from_str "1RB0RE_0LC1RA_1LD1RC_1RB0LC_1RG1RF_0RA0LG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18993_07 : ~halts (TM_from_str "1RB0RE_0LC1RA_1LD1RC_1RB0LC_1RG1RF_0RD0LG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18993_08 : ~halts (TM_from_str "1RB0RE_0LC1RA_1RF0LD_0RE0RG_1LB1RC_0RE0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18993_09 : ~halts (TM_from_str "1RB0RE_0LC1RA_1RF0LD_0RE1LB_1LB1RC_1LB0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_18993_10 : ~halts (TM_from_str "1RB0RE_0LC1RD_1LD1LA_1RE1RF_0LA1LB_0RB0RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_18993_11 : ~halts (TM_from_str "1RB0RE_0LC1RD_1RC1RD_0LA1RG_1LF1RC_0LB---_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B C G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18993_12 : ~halts (TM_from_str "1RB0RE_0LC1RE_1LD1RC_1RB0LC_1RF1RG_0RD0RE_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18993_13 : ~halts (TM_from_str "1RB0RE_0LC1RF_0LD1LD_1RA0LF_0RB0RC_0RC0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C B [0] [0] [1;0] [0] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18993_14 : ~halts (TM_from_str "1RB0RE_0LC1RF_0LD1LD_1RA0LF_0RB0RC_1RA0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.
