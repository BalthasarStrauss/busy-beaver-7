(* SBC7_18485.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18485) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_18485_00 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_0LF1LE_1LA0LG_1RC1LA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E B [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1 *)
Lemma sbc7_18485_01 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_0LF1LE_1LA0LG_1RE1LA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_18485_02 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_0LF1LE_1LA0LG_1RG1LA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E B [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_18485_03 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_0LF1LE_1LA0LG_1RG1LA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E B [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1 *)
Lemma sbc7_18485_04 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_0LG1LE_1LF0LC_1RB---_1RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18485_05 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RF_0RE1LD_0LA0LC_1RB1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18485_06 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RF_0RE1LD_0LA0LC_1RB1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18485_07 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RF_0RE1LD_0LA0LC_1RB1RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18485_08 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RF_0RE1LD_0LF0LC_1RB1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18485_09 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RF_0RE1LD_0LF0LC_1RB1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18485_10 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RF_1LA0LE_1LF---_0RG0LD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_18485_11 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RF_1LA0RE_1LB---_1RG0LC_1LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18485_12 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RF_1RB1LE_0RE0LC_1RB1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18485_13 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RF_1RB1LE_0RF0LG_1RB0LC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18485_14 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RF_1RB1LE_0RF0LG_1RB0LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
