(* SBC7_18642.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18642) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18642_00 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD---_1LE0RF_1LA0LE_0RG0LA_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18642_01 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD---_1LE0RF_1LA0LE_0RG0LD_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18642_02 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD---_1LE0RF_1LA0LE_0RG0LE_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=011001 d1=010101 d1a=- *)
Lemma sbc7_18642_03 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD0LD_0RE0LG_1LF0RA_0LC---_1RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D D A [0] [1] [0;1;0;1] [1] [0;1;1;0;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18642_04 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD0LG_1LA0RE_1RC1LF_0RF0LD_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18642_05 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD0RC_1LA0RE_1RC1LF_0RF0LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18642_06 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD0RG_1LA0RE_1RC1LF_0RF0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18642_07 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1LG_1LA0RE_1RC1LF_0RF0LD_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18642_08 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1LG_1LA1RF_1LA0LE_0LG1RC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18642_09 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1LG_1LE1RF_1LA0LE_0LG1RC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18642_10 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RD_1RE0RF_1LA1LE_0RG1RA_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18642_11 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RF_0LE---_0LA1LE_0RG0RB_1LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18642_12 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RG_1LA0RE_1RC1LF_0RF0LD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18642_13 : ~halts (TM_from_str "1RB0LE_1RC0RD_0LD---_1RF0LE_1LA1RE_1RA0RG_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18642_14 : ~halts (TM_from_str "1RB0LE_1RC0RD_0LD0RA_0RG1RE_1LF---_0LD0LF_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
