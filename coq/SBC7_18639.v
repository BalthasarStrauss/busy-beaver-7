(* SBC7_18639.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18639) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18639_00 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD1LF_0LA0RA_0RC1LD_---0RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18639_01 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD1LF_0LA0RE_0RC1LD_---0RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18639_02 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD1LF_0LA0RE_1RC1LD_---0RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18639_03 : ~halts (TM_from_str "1RB0LE_1RC0LG_1LD0RA_0LC0LA_0LF0RC_0RB1RC_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18639_04 : ~halts (TM_from_str "1RB0LE_1RC0LG_1LD0RA_0LE0LA_0LF0RC_0RB1RC_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18639_05 : ~halts (TM_from_str "1RB0LE_1RC0LG_1LD0RA_1LA0LA_0LF1RD_0RB1RC_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_18639_06 : ~halts (TM_from_str "1RB0LE_1RC0LG_1LD1RA_0LF0LA_0RC1RD_0RB1LD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18639_07 : ~halts (TM_from_str "1RB0LE_1RC0LG_1RD---_1LA0RE_1RG1LF_0RF0LD_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18639_08 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD0LE_1RG0RE_1LF0RG_0LC---_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18639_09 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD0RE_1LA1RD_1RB1LF_0RF0LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18639_10 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0LG_0LF0LA_1LD1RG_0RA---_1LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18639_11 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_---0LA_0LF1RG_0RB1RC_1LG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1011 *)
Lemma sbc7_18639_12 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_0LE0LA_0LF0RC_0RG1RC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18639_13 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_0LF0LA_0RD0RC_1LG---_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18639_14 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_0LG0LA_0LF0RC_0RB1RC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.
