(* SBC7_17041.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17041) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17041_00 : ~halts (TM_from_str "1RB1RE_0RC1LE_1LD1RG_0LA0RB_0LF---_1RE0LB_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17041_01 : ~halts (TM_from_str "1RB1RE_0RC1LE_1LD1RG_0LA0RB_0LF0LA_---1LA_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17041_02 : ~halts (TM_from_str "1RB1RE_0RC1LE_1LD1RG_0LA0RB_0LF0LA_---1LA_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17041_03 : ~halts (TM_from_str "1RB1RE_0RC1LE_1LD1RG_0LA0RB_0LF0LA_---1LA_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17041_04 : ~halts (TM_from_str "1RB1RE_0RC1LE_1LD1RG_0LA0RB_0LF0LG_---1LA_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17041_05 : ~halts (TM_from_str "1RB1RE_0RC1LE_1LD1RG_0LA0RB_0LF0LG_---1LC_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17041_06 : ~halts (TM_from_str "1RB1RE_0RC1LE_1RD---_0LA1LA_1LD0RF_0RG0LD_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17041_07 : ~halts (TM_from_str "1RB1RE_0RC1LE_1RD---_0LA1LA_1LD0RF_0RG0LD_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17041_08 : ~halts (TM_from_str "1RB1RE_0RC1LE_1RD---_0LA1LA_1LD0RF_0RG0LF_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17041_09 : ~halts (TM_from_str "1RB1RE_0RC1LE_1RD0LD_0LA1LB_0RF0RG_1LF1RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17041_10 : ~halts (TM_from_str "1RB1RE_0RC1LE_1RD1LA_0LE0RG_1LC0RF_0RD0LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17041_11 : ~halts (TM_from_str "1RB1RE_0RC1LE_1RD1LA_0LE0RG_1LC0RF_0RD0LF_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17041_12 : ~halts (TM_from_str "1RB1RE_0RC1LE_1RD1LA_1LB0RG_1LC0RF_0RD0LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17041_13 : ~halts (TM_from_str "1RB1RE_0RC1LE_1RD1RA_0LB1LB_0LF0RG_1RB0LB_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17041_14 : ~halts (TM_from_str "1RB1RE_0RC1LF_0LD0RA_1LA---_0RC0RD_1RA0LG_0RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
