(* SBC7_18507.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18507) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18507_00 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1LG_1LA0RE_1RC1LF_0RF0LD_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18507_01 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1RB_1LA0RE_1RC1LF_0RF0LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18507_02 : ~halts (TM_from_str "1RB0LE_0LB0RC_1RD1RG_1LA0RE_1RC1LF_0RF0LD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G E [1] [1] [0;1] [1] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18507_03 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD---_0LE1RA_0RF1LG_1LG0RA_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18507_04 : ~halts (TM_from_str "1RB0LE_0LC---_---0RD_0RE0LF_1LF1RG_0LG0RA_1RD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F G B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18507_05 : ~halts (TM_from_str "1RB0LE_0LC---_0LA1LD_1RE0LA_0RF1RE_1LB1RG_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [1] [0;1] [1] [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18507_06 : ~halts (TM_from_str "1RB0LE_0LC---_0LA1LD_1RE0RG_1LD0RF_1RD0RB_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18507_07 : ~halts (TM_from_str "1RB0LE_0LC---_0LF0RD_0RE0LG_1LC1RF_1RD1LG_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18507_08 : ~halts (TM_from_str "1RB0LE_0LC---_0LF0RD_0RE0RB_1LF1RG_0LG0RA_1RD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18507_09 : ~halts (TM_from_str "1RB0LE_0LC---_0RD0RB_0RE0LF_1LF1RG_0LG0RA_1RD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18507_10 : ~halts (TM_from_str "1RB0LE_0LC---_1RE1LD_0RA0RG_0RF0LD_1LB1RC_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18507_11 : ~halts (TM_from_str "1RB0LE_0LC0LC_1RD0RC_1LA0RE_1RC1LF_0RF0LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18507_12 : ~halts (TM_from_str "1RB0LE_0LC0RA_1RD1LB_0RE0LF_1LB1RC_---0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18507_13 : ~halts (TM_from_str "1RB0LE_0LC0RA_1RD1LB_0RE0LF_1LB1RC_0RE0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18507_14 : ~halts (TM_from_str "1RB0LE_0LC0RA_1RD1LB_0RE0LF_1LB1RC_0RG0RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
