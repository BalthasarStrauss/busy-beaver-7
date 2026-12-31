(* SBC7_16699.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16699) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16699_00 : ~halts (TM_from_str "1RB1RC_0LC1RD_1RF0LD_0RE0LG_1LB---_0RA0RF_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16699_01 : ~halts (TM_from_str "1RB1RC_0LC1RD_1RF0LD_0RE0LG_1LB---_0RA0RF_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16699_02 : ~halts (TM_from_str "1RB1RC_0LC1RD_1RF0LD_0RE0LG_1LB---_0RA0RG_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16699_03 : ~halts (TM_from_str "1RB1RC_0LC1RD_1RF0LD_0RE0LG_1LB---_0RA0RG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16699_04 : ~halts (TM_from_str "1RB1RC_0LC1RD_1RF0LD_0RE0LG_1LB---_0RA0RG_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16699_05 : ~halts (TM_from_str "1RB1RC_0LC1RD_1RF0LD_0RE0LG_1LB---_0RA0RG_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_16699_06 : ~halts (TM_from_str "1RB1RC_0LC1RD_1RF0LD_0RE1LE_1LB1RG_0RA0LA_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16699_07 : ~halts (TM_from_str "1RB1RC_0LC1RD_1RF0LD_0RE1LE_1LB1RG_0RA0RB_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16699_08 : ~halts (TM_from_str "1RB1RC_0LC1RE_0RE0LD_1LA0LG_1RF0RB_1LC1RC_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16699_09 : ~halts (TM_from_str "1RB1RC_0LC1RE_1RD1LB_0RA0LG_1LA0RF_0LB---_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16699_10 : ~halts (TM_from_str "1RB1RC_0LC1RE_1RD1LB_0RA0RD_0RG0LF_0RC0LE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16699_11 : ~halts (TM_from_str "1RB1RC_0LC1RE_1RD1LB_0RA0RD_0RG0LF_0RC0LE_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16699_12 : ~halts (TM_from_str "1RB1RC_0LC1RE_1RD1LB_0RA1LD_0RG0RF_0LB0RD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16699_13 : ~halts (TM_from_str "1RB1RC_0LC1RE_1RD1LB_0RA1LD_0RG0RF_0LE0RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16699_14 : ~halts (TM_from_str "1RB1RC_0LC1RE_1RD1LB_0RA1LD_1RG0RF_0LB0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
