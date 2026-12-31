(* SBC7_18227.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18227) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=11 *)
Lemma sbc7_18227_00 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0RC_1LE0RB_0LA0LB_0RF0LG_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=11 *)
Lemma sbc7_18227_01 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0RC_1LE0RB_0LA0LB_1RF0LG_1RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18227_02 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0RC_1LE0RB_0LG0LB_0RF0LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_18227_03 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0RC_1LE0RB_0RG0LB_0RF0LG_1LE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18227_04 : ~halts (TM_from_str "1RB---_1RC1LF_1RD1RC_1LE0RB_0LA0LB_1RF0LG_0RE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18227_05 : ~halts (TM_from_str "1RB---_1RC1LF_1RD1RC_1LE0RB_0LA0LB_1RF0LG_0RG1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18227_06 : ~halts (TM_from_str "1RB---_1RC1LF_1RD1RC_1LE0RB_0LA0LB_1RF0LG_1RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18227_07 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RD_0RG0LE_1LF0LE_1RG0LE_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18227_08 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RE_0LG0RC_1RF0LC_0RC0LB_0RE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18227_09 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RE_1RB0LE_0RG0LF_1LD0LG_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18227_10 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RE_1RB0LE_0RG0LF_1LD0LG_0LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18227_11 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RE_1RB0LE_0RG0LF_1LD1RC_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18227_12 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RE_1RB0LE_0RG0LF_1LD1RC_0LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18227_13 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RE_1RB0LE_0RG0LF_1LD1RF_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18227_14 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RE_1RB0LE_0RG0LF_1LD1RF_0LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
