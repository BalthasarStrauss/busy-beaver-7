(* SBC7_16823.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16823) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16823_00 : ~halts (TM_from_str "1RB1RD_0RC0LB_1RD---_1LE0RE_0RG0LF_0LA1RA_0LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16823_01 : ~halts (TM_from_str "1RB1RD_0RC0LB_1RD0LF_1LD0LE_0LA1RA_1LG0RB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_16823_02 : ~halts (TM_from_str "1RB1RD_0RC0LB_1RD0RG_1LD0LE_0LA1LF_0RF1RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_16823_03 : ~halts (TM_from_str "1RB1RD_0RC0LB_1RD0RG_1LD0LE_0LA1LF_0RF1RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16823_04 : ~halts (TM_from_str "1RB1RD_0RC0LB_1RD1RE_0LE---_0RG1LF_0LA0LG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0100 d1a=- *)
Lemma sbc7_16823_05 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RA_0LE0RF_1LB0LD_1LG1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0100 d1a=- *)
Lemma sbc7_16823_06 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RA_0LE0RG_1LB1LF_0RB0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16823_07 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RA_0LE1RG_1RF0LF_0RC1LD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_16823_08 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RA_1LE0RG_1LA0LF_0RB0RF_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16823_09 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RA_1LE0RG_1LA0LF_1RA1RC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16823_10 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RA_1LE0RG_1LA1LF_1LB0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_16823_11 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RA_1LE0RG_1LA1LF_1RB0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16823_12 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RE_0LE---_0RG1RF_0LF1LG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16823_13 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RE_0LE1LG_0RG1RF_0LD---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16823_14 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RG_0LE---_1LD1LF_0LA0RB_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
