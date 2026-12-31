(* SBC7_18173.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18173) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18173_00 : ~halts (TM_from_str "1RB---_0LC1RG_0LF1RD_0RE0RA_1LC1RF_1RB0LG_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18173_01 : ~halts (TM_from_str "1RB---_0LC1RG_1RF0LD_0RE0RG_1LB1RC_0RE0RD_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18173_02 : ~halts (TM_from_str "1RB---_0LC1RG_1RF0LD_0RE1LB_1LB1RC_0LB0RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18173_03 : ~halts (TM_from_str "1RB---_0RC---_1LD1RE_0LE---_0RG0LF_0RC1LD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18173_04 : ~halts (TM_from_str "1RB---_0RC---_1LD1RE_0LE0RF_0RG0LF_1RC1LD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18173_05 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1LE_1LB0RF_1RD0RG_1RA1RE_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18173_06 : ~halts (TM_from_str "1RB---_0RC0LB_1RD1RC_1LE1RB_0LA0LF_1LF0RG_0LB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [0;1] [1] [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18173_07 : ~halts (TM_from_str "1RB---_0RC0LB_1RD1RC_1LE1RB_0LA0LF_1LF0RG_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [0;1] [1] [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18173_08 : ~halts (TM_from_str "1RB---_0RC0LB_1RD1RG_1LE1RB_0LA0LF_1LF0RG_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [1] [0;1] [1] [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_18173_09 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0RE_0LE1RG_1RA0LF_0LB0LC_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_18173_10 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0RE_0LE1RG_1RA0LF_1LD0LC_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18173_11 : ~halts (TM_from_str "1RB---_0RC0LD_0LC0LD_1LE0RF_1LA0LF_1RG1LB_1RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18173_12 : ~halts (TM_from_str "1RB---_0RC0LD_0LD0LD_1LE0RF_1LA0LF_1RG1LB_1RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18173_13 : ~halts (TM_from_str "1RB---_0RC0LD_1LA0LE_1LC0RE_1RF1LG_1RD0RF_0RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18173_14 : ~halts (TM_from_str "1RB---_0RC0LD_1LA0LE_1LC0RE_1RF1LG_1RD0RF_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
