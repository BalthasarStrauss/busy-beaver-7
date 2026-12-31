(* SBC7_19991.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19991) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19991_00 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RA_---1RE_1LF---_1RB0LA_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19991_01 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RA_---1RE_1LF0LE_0RD0LA_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19991_02 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RA_0RA1RE_1LF---_0LD0LA_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19991_03 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RA_1RE0RC_1LF---_0RD0LA_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19991_04 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RA_1RE0RC_1LF---_1RB0LA_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19991_05 : ~halts (TM_from_str "1RB1LG_1RC0RB_0RD0RA_0LE1LE_1LF---_1RB0LA_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19991_06 : ~halts (TM_from_str "1RB1LG_1RC0RB_0RD1RG_0LE0LD_1RF---_1LA0RC_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19991_07 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0RA_---1RE_1LD1LF_0RD0LA_1RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19991_08 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0RA_---1RE_1LF0LD_0RD0LA_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19991_09 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0RA_---1RE_1LF0LD_1RB0LA_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19991_10 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0RA_0LG0LE_1RB1LF_0RF0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19991_11 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0RA_1LF1RE_---1LF_1RB0LA_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19991_12 : ~halts (TM_from_str "1RB1LG_1RC0RC_0LD0RA_0RB1RE_1LF---_1RB0LA_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_19991_13 : ~halts (TM_from_str "1RB1LG_1RC0RC_0RD0RB_1RE0LE_1LD1LF_1LD1LA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C B [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_19991_14 : ~halts (TM_from_str "1RB1LG_1RC0RC_0RD0RB_1RE0LE_1LF1LE_1LA0LE_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C B [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.
