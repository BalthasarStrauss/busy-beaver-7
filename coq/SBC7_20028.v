(* SBC7_20028.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20028) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20028_00 : ~halts (TM_from_str "1RB1RA_1RC0LD_1RD0RG_1LE0RB_0RB0LF_0LA1LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20028_01 : ~halts (TM_from_str "1RB1RA_1RC0LD_1RD0RG_1LE0RB_1RE0LF_0LA1LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20028_02 : ~halts (TM_from_str "1RB1RA_1RC0LD_1RD1RG_1LE0RB_0RB0LF_0LA1LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20028_03 : ~halts (TM_from_str "1RB1RA_1RC0LD_1RD1RG_1LE0RB_1RE0LF_0LA1LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_20028_04 : ~halts (TM_from_str "1RB1RA_1RC0LF_1LD0RD_0RB0LE_1LD0RB_1LG---_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D B [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20028_05 : ~halts (TM_from_str "1RB1RA_1RC0LG_1RD1RF_0RE1RD_1LF1RC_0LB---_0LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=- *)
Lemma sbc7_20028_06 : ~halts (TM_from_str "1RB1RA_1RC0RA_1LD0RF_0LA0LE_0LE0LC_1RG0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=- *)
Lemma sbc7_20028_07 : ~halts (TM_from_str "1RB1RA_1RC0RA_1LD0RF_0LA0LE_0LF0LC_1RG0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=- *)
Lemma sbc7_20028_08 : ~halts (TM_from_str "1RB1RA_1RC0RA_1LD0RF_0LA0LE_0LF1RE_1RG0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_20028_09 : ~halts (TM_from_str "1RB1RA_1RC0RD_1LD1RF_0LA0LE_1LG1LD_0RB0LE_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_20028_10 : ~halts (TM_from_str "1RB1RA_1RC0RD_1LD1RF_0LA0LE_1LG1LD_0RB0LE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_20028_11 : ~halts (TM_from_str "1RB1RA_1RC0RD_1LD1RF_0LA0LE_1LG1LD_0RB1LG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20028_12 : ~halts (TM_from_str "1RB1RA_1RC0RD_1LD1RF_0LA0LE_1RG1LD_0RB0RE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_20028_13 : ~halts (TM_from_str "1RB1RA_1RC0RD_1LD1RF_0LA0LE_1RG1LD_0RB1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20028_14 : ~halts (TM_from_str "1RB1RA_1RC0RD_1LD1RF_0LA1RE_---1LF_0RB0LG_0LG1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.
