(* SBC7_18057.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18057) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_18057_00 : ~halts (TM_from_str "1RB---_1LC1RG_0RD0LD_1LE1RA_1LF0RC_0LB0RB_0RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D G [1] [0] [1;0;0] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18057_01 : ~halts (TM_from_str "1RB---_1LC1RG_0RG0LD_0LE0RC_1RF0LF_0RA1RC_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18057_02 : ~halts (TM_from_str "1RB---_1LC1RG_1RE1LD_1RC0LB_0LF0RE_1RE0RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_18057_03 : ~halts (TM_from_str "1RB---_1LC1RG_1RF0LD_0LE1RD_0RC1LC_1RB1RF_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18057_04 : ~halts (TM_from_str "1RB---_1RC0LC_0RD0LG_1RE0RA_1LF0RF_1RD1LB_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F A C [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_18057_05 : ~halts (TM_from_str "1RB---_1RC0LC_0RD0RE_1LC0LE_1LF0RF_1RG0LD_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A E [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18057_06 : ~halts (TM_from_str "1RB---_1RC0LC_0RD1LE_1LE1RF_0LB0RG_1RC0RG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18057_07 : ~halts (TM_from_str "1RB---_1RC0LC_0RD1LF_1RE0LG_0LC1RG_0LB0RG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18057_08 : ~halts (TM_from_str "1RB---_1RC0LC_0RD1LG_1RE0LF_1LD1RF_0RA0RC_0LB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18057_09 : ~halts (TM_from_str "1RB---_1RC0LC_0RD1RE_1LE1RF_0LB0RC_0RE0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18057_10 : ~halts (TM_from_str "1RB---_1RC0LC_0RD1RE_1LE1RF_0LB0RG_0RE1RD_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_18057_11 : ~halts (TM_from_str "1RB---_1RC0LC_0RD1RF_1LE0LD_0LF0LG_0RA0LF_1RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [1] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_18057_12 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RG_1LE0RB_1LB0LF_1LC0LD_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [0] [1] [1;0;1;1] [0;0;1;1] [0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18057_13 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RD_1RE0LF_1RF0LB_1LG1RB_0LD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B D [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_18057_14 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RE_1LC0LE_1LF0RF_0RG0LD_0LB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A E [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.
