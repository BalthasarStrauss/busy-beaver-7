(* SBC7_18652.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18652) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18652_00 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RF_0LA0LA_1LD0LE_1RA0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_18652_01 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RF_0LF0LA_1LD0LC_1RA0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_18652_02 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RF_0LF0LA_1LD0LC_1RA0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18652_03 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD1RA_0LF0LA_0RC1RD_1RE1LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18652_04 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD1RA_0LF0LA_0RC1RD_1RG1LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18652_05 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD---_1LA0RE_1RG1LF_0RF0LD_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=110101 d1=111101 d1a=111 *)
Lemma sbc7_18652_06 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0LD_0LA1RE_0RB1LF_0LD0RB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E E B [0] [1] [0;0;1] [1] [1;1;0;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18652_07 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RG_0LE0RB_1LF1RE_0RE0LA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18652_08 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RG_1LA0RE_1RC1LF_0RF0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18652_09 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1LC_1LA0RF_1RB1LD_---1LA_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18652_10 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1LC_1LA0RF_1RB1LD_---1LE_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18652_11 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1LC_1LA1RF_1RB1LD_---0RG_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18652_12 : ~halts (TM_from_str "1RB0LE_1RC1LA_0LC0RD_1RE1RC_1LB1RF_0RA0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18652_13 : ~halts (TM_from_str "1RB0LE_1RC1LA_0LD1RC_1RE0RD_1LB1RF_0RA0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E D [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18652_14 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD0RF_0LE---_1LB1RG_1RE0RF_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.
