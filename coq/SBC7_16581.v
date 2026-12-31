(* SBC7_16581.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16581) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_16581_00 : ~halts (TM_from_str "1RB1RA_0LC0RD_0RE0LD_1RA1RE_1RF---_1LG0LB_1LE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D A [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16581_01 : ~halts (TM_from_str "1RB1RA_0LC0RD_1RD0LD_0RE1LG_1LB1RF_0RB0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16581_02 : ~halts (TM_from_str "1RB1RA_0LC0RD_1RD0LD_0RE1RG_1LB1RF_0RB0LA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16581_03 : ~halts (TM_from_str "1RB1RA_0LC0RD_1RD1LB_0RE0LE_1LG1RF_0RB0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16581_04 : ~halts (TM_from_str "1RB1RA_0LC0RD_1RD1LB_0RE1RG_1LB1RF_0RB0LA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16581_05 : ~halts (TM_from_str "1RB1RA_0LC0RE_1LD1RC_0RC1LE_1RA0RF_0LB0RG_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [0] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16581_06 : ~halts (TM_from_str "1RB1RA_0LC0RE_1LD1RC_0RC1LE_1RA0RF_1RG0LB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16581_07 : ~halts (TM_from_str "1RB1RA_0LC0RE_1RE1RD_1LB1RF_0RD0LD_0RB1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_16581_08 : ~halts (TM_from_str "1RB1RA_0LC0RF_0RA1RD_1LE0LB_1LC0LD_1LC0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_16581_09 : ~halts (TM_from_str "1RB1RA_0LC0RF_0RA1RD_1LE0LB_1LC0LD_1RA1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_16581_10 : ~halts (TM_from_str "1RB1RA_0LC0RF_0RA1RD_1LE0LB_1LC0LD_1RA1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16581_11 : ~halts (TM_from_str "1RB1RA_0LC0RF_1LD1LC_1RE0LC_---0RA_0RE1RG_0LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16581_12 : ~halts (TM_from_str "1RB1RA_0LC0RF_1RF0LD_0RE0LD_1LB1RG_0RE---_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_16581_13 : ~halts (TM_from_str "1RB1RA_0LC0RG_0LC0RD_1LE---_0LF0RF_1LG0RC_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16581_14 : ~halts (TM_from_str "1RB1RA_0LC0RG_1RD0LD_0RE0LD_1LB1RF_0RB0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
