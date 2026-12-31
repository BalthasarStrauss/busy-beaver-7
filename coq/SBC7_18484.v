(* SBC7_18484.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18484) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18484_00 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1LE_0RF1LF_0RD0LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18484_01 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1LE_0RF1LF_0RF0LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18484_02 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1LE_0RF1LG_---0LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18484_03 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1LE_0RF1LG_1LA0LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18484_04 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1LE_0RF1LG_1LA0LF_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18484_05 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1LE_0RF1RG_---0LG_1LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18484_06 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1LE_1RF1LF_0RD0LG_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18484_07 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1LE_1RF1LF_1RF0LG_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18484_08 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RF1LE_0RE0LC_1RC1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_18484_09 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_0LF1LE_1LA0LC_0LG1LA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E B [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1 *)
Lemma sbc7_18484_10 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_0LF1LE_1LA0LC_1RC1LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_18484_11 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_0LF1LE_1LA0LC_1RE1LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E B [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_18484_12 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_0LF1LE_1LA0LE_0LG1LA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E B [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_18484_13 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_0LF1LE_1LA0LE_1RC1LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E B [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_18484_14 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_0LF1LE_1LA0LE_1RE1LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E B [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.
