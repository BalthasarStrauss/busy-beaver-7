(* SBC7_18134.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18134) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18134_00 : ~halts (TM_from_str "1RB0LB_1LC---_1RD0LB_1RE1LD_0RG0RF_1RG0LD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18134_01 : ~halts (TM_from_str "1RB0LB_1LC0LG_0LD0LB_1RE---_0RE1RF_1RG0RA_1LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G F [0] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18134_02 : ~halts (TM_from_str "1RB0LB_1LC0RD_---0LD_0RE1LG_1LF0RA_1RC1RE_1RG1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_18134_03 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LF0RB_1RE0RG_0RB0RA_1LA0LB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_18134_04 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LF0RB_1RE1RG_0RB0RA_1LA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18134_05 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RD0LD_0RE0LF_1RA---_0LG1RC_1LC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E D [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18134_06 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LA0LD_1RA1RB_1RF1RB_0RB0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18134_07 : ~halts (TM_from_str "1RB0LB_1LC0RE_0RE1LD_0RA0RE_0RG0LF_1RD---_1LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G D [1] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_18134_08 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RG0LD_1LA0LF_1RF---_1LA0RC_1RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F G [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_18134_09 : ~halts (TM_from_str "1RB0LB_1LC0RF_0RC1LD_1LE0RA_1RE1RD_1RA0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18134_10 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RC1LD_0RA1RE_0LB0RA_0RE0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18134_11 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RC1LD_0RA1RE_1LD0RA_0RE0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18134_12 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RE0LD_0RE0RB_0LB0RA_0RE1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18134_13 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RD0LB_1RF0RE_0LC1RF_0RA0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_18134_14 : ~halts (TM_from_str "1RB0LB_1LC1LA_1RE0RD_0RF0LE_1LA1RD_1RA1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [0;1;0] 15000%N. Qed.
