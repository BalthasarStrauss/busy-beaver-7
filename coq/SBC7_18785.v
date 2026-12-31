(* SBC7_18785.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18785) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18785_00 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RF0LD_1RA1LE_0RE0LB_1LC0RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18785_01 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RF0LD_1RA1LE_0RE0LB_1LG0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18785_02 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RF0LD_1RA1LE_0RE0LF_1LC0RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18785_03 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RF0LD_1RA1LE_0RE0LF_1LC0RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18785_04 : ~halts (TM_from_str "1RB0LG_1LC0RE_---0LD_1RE0LA_0RF1LG_0LA1RD_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18785_05 : ~halts (TM_from_str "1RB0LG_1LC0RE_---0LD_1RE0LA_0RF1LG_0LG1RD_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18785_06 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LA0LD_1RA0RC_1RF1RB_0RB0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18785_07 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LA0LD_1RA1RB_1RF1RB_0RB0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18785_08 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LA0LD_1RA1RG_1RF1RB_0RB0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18785_09 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LA0LD_1RE---_1RF1RC_0RB1RF_0LF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18785_10 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LD0LB_1LA0LB_1RF1RF_0RB0RF_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18785_11 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LD0LB_1LA1LG_1RF0LB_0RB0RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18785_12 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LD0LB_1LA1LG_1RF1LG_0RB0RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18785_13 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LE1RD_0RB0RD_1LF0LB_0RC0LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18785_14 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LG0LD_0LE---_1RF0LB_0RB0RF_1LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
