(* SBC7_16893.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16893) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16893_00 : ~halts (TM_from_str "1RB1RD_1RC0RA_1RD1RD_1RE0RB_1RF0LG_0LE---_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_16893_01 : ~halts (TM_from_str "1RB1RD_1RC0RB_0LA0LA_0RE---_1LF1RA_0LG0LC_1RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E B [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16893_02 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LA0LG_---1LE_1RC0LF_1LC0RA_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LB_1RA0RG_---1RE_1LC0RF_1RC0LA_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_16893_03 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LA1RG_---1LE_1LA1LF_1RE0LC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_16893_04 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LA1RG_---1LE_1LE1LF_1RE0LC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_16893_05 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LD0LG_0LE0LA_0RA1LF_0RF0LC_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_16893_06 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LD0RA_0LE0LA_0RA1LF_0RF0LG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16893_07 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LD1LE_1RF0LC_0LD0RF_0RG0RA_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16893_08 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LD1LE_1RG0LC_0LF0RG_1RG---_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16893_09 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LD1RF_---0LE_1LA0LF_0RB0LG_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16893_10 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LD1RG_0RF1LE_0LC0LC_---1LA_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16893_11 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LD1RG_0RF1LE_1RD0LC_---1LA_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16893_12 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LD1RG_0RF1LE_1RD0LC_---1LA_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16893_13 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LD1RG_1RF1LE_1RD0LC_---0RB_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_16893_14 : ~halts (TM_from_str "1RB1RD_1RC0RC_0LA0RG_1LE---_0LA0LF_0RD0LB_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G C [0] [0] [1;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.
