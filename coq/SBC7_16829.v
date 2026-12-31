(* SBC7_16829.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16829) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16829_00 : ~halts (TM_from_str "1RB1RD_0RC0LF_1RD---_1LE0RE_0RG1LA_0LE0LA_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16829_01 : ~halts (TM_from_str "1RB1RD_0RC0LF_1RD---_1LE0RE_0RG1LA_0RB0LA_1LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16829_02 : ~halts (TM_from_str "1RB1RD_0RC0LF_1RD---_1LE0RE_0RG1LA_0RB0LA_1LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16829_03 : ~halts (TM_from_str "1RB1RD_0RC0LF_1RD---_1LE0RE_0RG1LA_0RE0LA_1LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16829_04 : ~halts (TM_from_str "1RB1RD_0RC0LF_1RD---_1LE0RE_0RG1LA_1RB0LA_1LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16829_05 : ~halts (TM_from_str "1RB1RD_0RC0LF_1RD---_1LE0RE_0RG1LA_1RD0LA_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16829_06 : ~halts (TM_from_str "1RB1RD_0RC0LF_1RD---_1LE0RE_0RG1LA_1RG0LA_0LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16829_07 : ~halts (TM_from_str "1RB1RD_0RC0LF_1RD0RB_1LE0RE_1RG1LA_---0LA_0LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16829_08 : ~halts (TM_from_str "1RB1RD_0RC0LF_1RD0RB_1LE0RE_1RG1LA_---0LA_1LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_16829_09 : ~halts (TM_from_str "1RB1RD_0RC0LF_1RD0RC_1LE0RE_1RG1LA_---0LA_1LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [1;0;1;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16829_10 : ~halts (TM_from_str "1RB1RD_0RC0LG_0LD0RA_1LE0RB_1RC1LF_0RG0LB_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16829_11 : ~halts (TM_from_str "1RB1RD_0RC0LG_0LD0RA_1LE0RB_1RC1LF_0RG0LD_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16829_12 : ~halts (TM_from_str "1RB1RD_0RC0LG_0LD1RA_1RE0LD_1LF1LD_0RB0LA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16829_13 : ~halts (TM_from_str "1RB1RD_0RC0LG_0RD0RB_1LE1RA_0LF0RB_0LA0RE_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16829_14 : ~halts (TM_from_str "1RB1RD_0RC0LG_0RD0RB_1LE1RA_0LF0RB_0LA1LC_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
