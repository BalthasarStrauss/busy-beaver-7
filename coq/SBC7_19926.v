(* SBC7_19926.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19926) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19926_00 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD1RG_0RE1LA_1LF---_1RG1RD_1LB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19926_01 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD1RG_0RE0LA_1LF---_0LA1LF_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19926_02 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD1RG_0RE0LA_1RF---_0LA1LF_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19926_03 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD1RG_0RE0LD_1LF---_0LA1LF_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19926_04 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD1RG_0RE0LF_1LF---_0LA1LF_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19926_05 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD1RG_0RE0LF_1RF---_0LA1LF_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19926_06 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD1RG_1RE0LA_1LD---_0LA1LF_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19926_07 : ~halts (TM_from_str "1RB1LF_1RC0RC_1RD1RG_1RE0LF_1LD---_0LA1LF_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19926_08 : ~halts (TM_from_str "1RB1LF_1RC0RD_0LB0RD_1RE1LF_0LA1RG_0LE1LG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G D [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19926_09 : ~halts (TM_from_str "1RB1LF_1RC0RD_0LD1RG_1RA0LE_1LD1RE_---0LG_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_19926_10 : ~halts (TM_from_str "1RB1LF_1RC0RD_0RD0LD_1LE0RE_0LA0LD_---1LG_0RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_19926_11 : ~halts (TM_from_str "1RB1LF_1RC0RD_0RD0LD_1LE0RE_0LA0LD_---1LG_1RG1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_19926_12 : ~halts (TM_from_str "1RB1LF_1RC0RD_0RD1RC_1LE0RE_0LA0LD_---1LG_0RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_19926_13 : ~halts (TM_from_str "1RB1LF_1RC0RD_0RD1RC_1LE0RE_0LA0LD_---1LG_1RG1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19926_14 : ~halts (TM_from_str "1RB1LF_1RC0RD_1LB0RA_0RC1LE_0LF---_0RG0LC_0LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.
