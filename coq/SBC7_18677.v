(* SBC7_18677.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18677) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18677_00 : ~halts (TM_from_str "1RB0LF_0LC1LD_0LA1RD_0RE0RG_1LC1RA_0RE1LC_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18677_01 : ~halts (TM_from_str "1RB0LF_0LC1LD_1LA0RD_1RE0LA_0RF1RG_1LA0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D G [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18677_02 : ~halts (TM_from_str "1RB0LF_0LC1LE_0LA1RD_0RE0RG_1LC1RA_0RE1LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18677_03 : ~halts (TM_from_str "1RB0LF_0LC1LF_0LA1RD_0RE0RG_1LC1RA_0RE1LC_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18677_04 : ~halts (TM_from_str "1RB0LF_0LC1LG_0RE0RD_1RE---_1RF0RB_1LB1RC_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_18677_05 : ~halts (TM_from_str "1RB0LF_0LC1RA_0RD0RB_1RE0RB_1LA0RC_0LG---_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_18677_06 : ~halts (TM_from_str "1RB0LF_0LC1RA_0RD0RB_1RE1RB_1LA0RC_0LG---_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [0;1] [1] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18677_07 : ~halts (TM_from_str "1RB0LF_0LC1RA_1RD0LD_0RE0RF_1LB1RC_0LE0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18677_08 : ~halts (TM_from_str "1RB0LF_0LC1RA_1RD0RB_1RE0LE_1LA0RC_---0LG_1LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18677_09 : ~halts (TM_from_str "1RB0LF_0LC1RA_1RD0RB_1RE0LE_1LA0RC_---0LG_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18677_10 : ~halts (TM_from_str "1RB0LF_0LC1RA_1RD0RB_1RE1LE_1LA0RC_---0LG_1LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18677_11 : ~halts (TM_from_str "1RB0LF_0LC1RA_1RD1LB_0RE0LG_1LB1RC_0RD1LB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18677_12 : ~halts (TM_from_str "1RB0LF_0LC1RB_1RE0RD_1RE---_1LA0RF_1RC1LG_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18677_13 : ~halts (TM_from_str "1RB0LF_0LC1RC_---1RD_1RE0RF_1LA0RG_1LE1RE_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E F [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18677_14 : ~halts (TM_from_str "1RB0LF_0LC1RC_0LA1RD_0RE0RG_1LC1RA_0RE1LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
