(* SBC7_18021.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18021) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18021_00 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_1LE0RC_0LF0LD_0RB0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_18021_01 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_1LF1LA_0LA---_0RB1RG_0LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_18021_02 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD0RF_1LA0RB_0LC1LB_1RG---_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A A E [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_18021_03 : ~halts (TM_from_str "1RB0LD_1RC0RF_0RD0RG_1LE0LC_1LA0RE_---1LG_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [1] [1;1;0] [1] [1;0;1;0;1;1] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18021_04 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RE_1LE1RE_0RF0RF_0LC0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_18021_05 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RF_0RB1RE_1LA1LF_0RB0LE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_18021_06 : ~halts (TM_from_str "1RB0LD_1RC0RG_1RD1RE_1LC0LG_1RG1RF_0LD---_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G E [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18021_07 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0LD_1LB1RE_0RC0RF_1RG---_1RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E G [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18021_08 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RC_1LB1RE_0RF0RB_0RG0LD_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18021_09 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RC_1LB1RE_0RF0RB_1RG0LD_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18021_10 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RC_1LB1RE_0RF0RG_1RD0LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18021_11 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RC_1LE1RF_1RC1LA_0RA0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18021_12 : ~halts (TM_from_str "1RB0LD_1RC1LA_1RD0RF_1LB1RE_0RA0RB_1RD0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18021_13 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LA1RE_0RG1LA_---0RF_1RA1RG_1RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18021_14 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD1RE_0LB1LA_---0RF_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.
