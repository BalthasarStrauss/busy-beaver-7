(* SBC7_18097.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18097) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18097_00 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RG_0LF1LE_0RE0LC_---1RA_1RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18097_01 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1RG_1RD1RE_1LF---_0LB0LC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G B [0] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18097_02 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1RG_1RD1RE_1LF---_0RC0LC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18097_03 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1RG_1RD1RE_1LF---_1LE0LC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G B [0] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18097_04 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1RG_1RD1RE_1LF---_1RB0LC_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18097_05 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LB1RG_0LF1RE_1LA1RB_0LE1LB_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18097_06 : ~halts (TM_from_str "1RB0LD_1RC0RE_0LA1RG_1LA1RD_1LF---_1RC0RC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101011 d1=101001 d1a=- *)
Lemma sbc7_18097_07 : ~halts (TM_from_str "1RB0LD_1RC0RF_0RD0RG_1LE0LC_1LA0RC_---1LB_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [1] [1;1;0] [1] [1;0;1;0;1;1] [1;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18097_08 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD1RA_0LE---_0LG1LB_1RG1RG_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18097_09 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RA_1LA0LE_0LF1RF_0RB1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_18097_10 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RE_1RE1LE_0RF0LE_0LB1RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_18097_11 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RF_0RB1RE_1LA1LF_0RB0LE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_18097_12 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RF_0RB1RE_1LA1LF_0RB0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_18097_13 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RF_0RG1RE_1LA1LF_0RB0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18097_14 : ~halts (TM_from_str "1RB0LD_1RC0RG_1RD1LF_1LE---_1RF0RC_1LB0RA_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
