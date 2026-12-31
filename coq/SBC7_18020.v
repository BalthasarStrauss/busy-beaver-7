(* SBC7_18020.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18020) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18020_00 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RF_1LE0LC_1LA0LG_1RA0RC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18020_01 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RG_1LE0LF_1LA0LA_0RD---_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18020_02 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RF_0LE0LE_0RC0LA_1RG---_0RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18020_03 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RF_0LG1LE_0RF0LC_1RB0LC_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18020_04 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RF_0LG1LE_0RF1LE_1RB0LC_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18020_05 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RG_0LF1LE_0RE0LC_---1RG_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18020_06 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1RF_1LG1LE_0RC---_1LG0RA_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18020_07 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1RF_1RD1RE_1LE0LC_0RE0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F B [0] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18020_08 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1RG_1RD1RE_1LF---_0RB0LC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G B [0] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18020_09 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1RG_1RD1RE_1LF---_1RA0LC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18020_10 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1RG_1RD1RE_1LF---_1RB0LC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18020_11 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1RG_1RD1RE_1LF---_1RC0LC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18020_12 : ~halts (TM_from_str "1RB0LD_1RC0RC_0LA0RE_1LA1RD_1RF1RG_0RA0RE_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18020_13 : ~halts (TM_from_str "1RB0LD_1RC0RE_0LA1RF_1LA1RD_1LB---_0RA0RG_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18020_14 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RF_1LA1RD_0LA---_1RC1RG_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
