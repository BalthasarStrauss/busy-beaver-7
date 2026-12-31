(* SBC7_18165.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18165) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18165_00 : ~halts (TM_from_str "1RB---_0LC---_1LD0LC_1RE0RG_1LD0RF_1RD1RA_0RE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18165_01 : ~halts (TM_from_str "1RB---_0LC0LC_1LF0RD_1RE1LG_1RC0RE_0LA0LD_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18165_02 : ~halts (TM_from_str "1RB---_0LC0LC_1LF0RD_1RE1LG_1RC0RE_0LA0LD_0RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18165_03 : ~halts (TM_from_str "1RB---_0LC0LC_1LF0RD_1RE1LG_1RC0RE_1LA0LD_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18165_04 : ~halts (TM_from_str "1RB---_0LC0LC_1LF0RD_1RE1LG_1RC0RE_1LA0LD_0RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18165_05 : ~halts (TM_from_str "1RB---_0LC0LC_1LF0RD_1RE1LG_1RC0RE_1LA0LD_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18165_06 : ~halts (TM_from_str "1RB---_0LC0LD_0RB0LD_1LE0RF_1LA0LF_1RG1LC_1RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18165_07 : ~halts (TM_from_str "1RB---_0LC0LD_0RB1LC_1LE0RF_1LA0LF_1RG1LC_1RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18165_08 : ~halts (TM_from_str "1RB---_0LC0LD_0RC0LD_1LE0RF_1LA0LF_1RG1LC_1RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18165_09 : ~halts (TM_from_str "1RB---_0LC0LD_1LD0RC_0LE0RG_1RF0LF_1RB1LD_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18165_10 : ~halts (TM_from_str "1RB---_0LC0LD_1RD0RC_1LE0RF_1LA0LF_1RC1LG_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18165_11 : ~halts (TM_from_str "1RB---_0LC0LD_1RD0RC_1LE0RF_1LA0LF_1RC1LG_0RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18165_12 : ~halts (TM_from_str "1RB---_0LC0LD_1RD0RC_1LE0RF_1LA0LF_1RC1LG_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18165_13 : ~halts (TM_from_str "1RB---_0LC0LD_1RF0LD_1LE0RC_1LA0LG_1RD0RF_0RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18165_14 : ~halts (TM_from_str "1RB---_0LC0LE_1RG1LD_0RB1LD_1LF0RC_1LA0LC_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
