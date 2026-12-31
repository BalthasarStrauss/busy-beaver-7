(* SBC7_14946.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14946) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14946_00 : ~halts (TM_from_str "1RB0RE_1RC0LE_1LC0LD_1RE0LB_0RF1RG_0LG1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14946_01 : ~halts (TM_from_str "1RB0RE_1RC0LE_1LD0RC_0RA1LD_1RA1LF_0RB0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14946_02 : ~halts (TM_from_str "1RB0RE_1RC0LE_1LD0RF_0RC0LB_1LB0LE_1RG---_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F D [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14946_03 : ~halts (TM_from_str "1RB0RE_1RC0LE_1LD0RF_0RC0LE_1LB0LE_1RG---_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F D [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14946_04 : ~halts (TM_from_str "1RB0RE_1RC0LE_1RD0LB_1LC0RG_0RD0LF_1RC0LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14946_05 : ~halts (TM_from_str "1RB0RE_1RC0LE_1RD0LG_1LB---_1LF1LB_1RG1RE_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14946_06 : ~halts (TM_from_str "1RB0RE_1RC0LE_1RD0RG_0LB---_1LB0LF_0RG1RE_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14946_07 : ~halts (TM_from_str "1RB0RE_1RC0LF_0LD0RF_1LB0LE_0RC1LB_1RA1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14946_08 : ~halts (TM_from_str "1RB0RE_1RC0LF_0RD1LA_1LE1RB_0LB0RG_0RD1RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14946_09 : ~halts (TM_from_str "1RB0RE_1RC0LF_0RD1RG_1LE1RB_0RF---_0RD1LG_0LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14946_10 : ~halts (TM_from_str "1RB0RE_1RC0LF_1LD0RA_0RB0LA_0LC---_1LG1RE_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_14946_11 : ~halts (TM_from_str "1RB0RE_1RC0LF_1LD0RA_1LF1LA_1RG0LC_0RD1RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14946_12 : ~halts (TM_from_str "1RB0RE_1RC0LF_1LD0RC_0LB0RA_0RF1RD_1LE1LG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C A [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14946_13 : ~halts (TM_from_str "1RB0RE_1RC0LF_1LD1LF_0LB0LA_0LD---_0RD0RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14946_14 : ~halts (TM_from_str "1RB0RE_1RC0LF_1LD1LF_0LB0LA_0LD---_1RC0RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
