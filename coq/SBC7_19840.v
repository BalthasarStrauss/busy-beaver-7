(* SBC7_19840.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19840) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19840_00 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RA_0LF0LA_0RE0LC_0RA0RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19840_01 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RA_0LF0LE_1RF0LC_1RE0RC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19840_02 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RA_0LF0LE_1RF0LC_1RF0RC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19840_03 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RA_0RF0LA_0RE0LC_---1RC_1LG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19840_04 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RA_1LF0LA_0RE0LC_1RE---_0LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19840_05 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RA_1LF0LA_0RE0LC_1RE0RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19840_06 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RA_1RB0LA_0RE0LF_1LD---_0LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19840_07 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RA_1RE0LA_0RE0LF_1LD0RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_19840_08 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RA_1RF0LA_0RE0LC_---0RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [1] [1] [0;1] [1] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_19840_09 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RA_1RF0LA_0RE0LC_0RB0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [1] [1] [0;1] [1] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19840_10 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RA_1RF0LA_0RE0LC_1RC0RF_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19840_11 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RA_1RF0LA_0RE0LF_1LD0RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19840_12 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RA_1RG0LA_0RE0LF_1LD---_0LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19840_13 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RB_0LA0RC_0LA1RF_1LF0LE_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_19840_14 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RB_1RE0LA_1LD0LF_1LE1RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C D [0] [1] [1;1;0] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [1;1;0;1;1;0] [1] [0;1;0;1] 15000%N. Qed.
