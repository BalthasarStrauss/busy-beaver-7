(* SBC7_15788.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15788) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15788_00 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RE_0LF0RC_0RD0RG_0RG0LF_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_15788_01 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RE_0LG1LE_0RF0RG_0RB0RC_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C E [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_15788_02 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RF_0LE0LE_1LC0LF_0RG0RE_0RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_15788_03 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RF_0LE0LE_1LC0RB_0RG0RE_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_15788_04 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RF_0LE0LE_1LC0RG_1RD0RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_15788_05 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RF_0LE0RA_1LC0RB_0RG0RE_0RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_15788_06 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RF_0LE0RA_1LC0RB_0RG0RE_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_15788_07 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RF_0LE0RA_1LC0RB_0RG0RE_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_15788_08 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RF_0LG0LE_0RC0RE_1RD0RG_1LC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_15788_09 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RF_1LC0LE_1LC0RB_0RG0RE_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_15788_10 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RF_1RA0LE_1LC0LF_0RG0RE_0RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_15788_11 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RF_1RA0LE_1LC0RB_0RG0RE_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_15788_12 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RF_1RA0LE_1LC0RB_0RG0RE_1LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_15788_13 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RF_1RF0LE_1LD0LG_0RE0RC_1RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F C [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_15788_14 : ~halts (TM_from_str "1RB1LD_1RC---_0LC0LA_1LE0LA_1RF1RE_0RG0LE_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.
