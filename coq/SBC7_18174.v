(* SBC7_18174.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18174) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18174_00 : ~halts (TM_from_str "1RB---_0RC0LD_1LB0LD_1LE0RF_1LA0LF_1RG1LB_1RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18174_01 : ~halts (TM_from_str "1RB---_0RC0LD_1LC0LD_1LE0RF_1LA0LF_1RG1LB_1RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18174_02 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0LD_1LE0RF_1LA0LF_1RG1LB_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18174_03 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0LG_1LE0RF_1LA0LF_1RC1LB_1LE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1101 d1a=- *)
Lemma sbc7_18174_04 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0LG_1LE1RF_1LA0LF_1RC1LG_1LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [1] [0;1] [1] [1;0;0;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_18174_05 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RA_0LE0RB_0LF1RE_1LG1RF_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_18174_06 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RA_0LE0RB_0LF1RF_1LG1RF_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18174_07 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RC_1LE0RF_1LA0LF_1RC1LG_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18174_08 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RC_1LE0RF_1LA0LF_1RC1LG_0RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_18174_09 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1RC_1LE0RB_0LG0LF_1LG0LA_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_18174_10 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1RC_1LE0RB_0RF0LF_1LG0LA_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_18174_11 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1RC_1LE0RB_0RF0LF_1LG0LA_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1100 d1=1010 d1a=101 *)
Lemma sbc7_18174_12 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1RC_1LE0RB_0RF0LF_1LG0LA_0RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E B C [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_18174_13 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1RC_1LE0RB_0RF0LF_1LG0LA_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_18174_14 : ~halts (TM_from_str "1RB---_0RC0LD_1RD1RC_1LE0RB_1LA0LF_1LG0LA_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.
