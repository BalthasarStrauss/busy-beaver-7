(* SBC7_19816.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19816) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19816_00 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RA_1RF0LA_0RE0LF_1LD1LG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19816_01 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RA_1RG0LA_0RE0LF_1LD---_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19816_02 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RA_1RG0LA_0RE0LF_1LD---_0LB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19816_03 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RA_1RG0LA_0RE0LF_1LD---_0LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19816_04 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RA_1RG0LA_0RE0LF_1LD---_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19816_05 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RA_1RG0LA_0RE0LF_1LD---_1LB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=111 *)
Lemma sbc7_19816_06 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RA_1RG0LA_0RE0LF_1LD1LG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19816_07 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RA_1RG0LA_0RF1LE_---0LC_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [1] [0;1] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19816_08 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RE_0RA0LE_1RB1LF_0RF0LG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19816_09 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RF_0LE0LA_0RF0LG_1RB0LC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19816_10 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RF_0LE0LA_0RF0LG_1RB0LG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19816_11 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RF_0LE0LA_0RF1LG_1RB0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19816_12 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RF_0LE0LA_0RF1LG_1RB0LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19816_13 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RF_0LE0LA_0RF1RG_1RB0LC_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19816_14 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RF_0LE0LA_0RF1RG_1RB0LC_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
