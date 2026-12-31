(* SBC7_18094.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18094) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18094_00 : ~halts (TM_from_str "1RB0LD_1LC0RE_0RB0LD_1LA0LD_1RF1RG_1RB0RC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18094_01 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LE0LD_1RC0LG_1RA0RB_0RE1RB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18094_02 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RA0LB_1LE0RC_0RF0LB_1RD1RG_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_18094_03 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA0LD_0RE1LB_1RA---_0RA0RG_1RD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18094_04 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RD1LC_1RE0RA_1LF1RG_0RD0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18094_05 : ~halts (TM_from_str "1RB0LD_1LC0RG_0RA0LB_1LE0RC_0RF0LB_1RG1RF_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C G [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_18094_06 : ~halts (TM_from_str "1RB0LD_1LC0RG_0RE0RD_0RB1RC_0LF0LC_1LA1RB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F C [0] [1] [1;0;1;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18094_07 : ~halts (TM_from_str "1RB0LD_1LC0RG_1RE0RD_0RB1RC_1RF1LB_1LA---_0LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18094_08 : ~halts (TM_from_str "1RB0LD_1LC1LG_1RE0RD_0LD1LB_1RD1RF_0RC0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18094_09 : ~halts (TM_from_str "1RB0LD_1LC1RE_---0LD_1LA1RB_1LB1RF_0RA0RG_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18094_10 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LE0LD_1LC0LE_0RF0RG_1RB0RA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_18094_11 : ~halts (TM_from_str "1RB0LD_1LC1RE_0RA0LB_1LA1RF_0RF0LB_0LF1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B A [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_18094_12 : ~halts (TM_from_str "1RB0LD_1LC1RE_0RA0LB_1LA1RF_0RF0RE_0LF1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B A [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_18094_13 : ~halts (TM_from_str "1RB0LD_1LC1RE_0RA0LB_1LA1RG_0RF0RC_0LF1RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B A [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_18094_14 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LD1RD_0RB1LA_1RG0RF_---0RG_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.
