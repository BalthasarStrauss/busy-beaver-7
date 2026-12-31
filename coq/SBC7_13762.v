(* SBC7_13762.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13762) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13762_00 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1LE_0RE1LF_0RG---_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13762_01 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1LE_0RE1LF_0RG---_0LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13762_02 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1LE_0RF0LE_0LC1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13762_03 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1LE_0RF0LG_0LC0LE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13762_04 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1LE_0RF0LG_0RE1LF_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13762_05 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1LE_0RF1LG_0LC0LE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13762_06 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1LE_0RF1LG_0LC0LG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13762_07 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RD_1RB1LE_0RF1RG_0LC0LE_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_13762_08 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_0LF1LE_1LA0LC_1RE0LG_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E B [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_13762_09 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_1LF1LE_1LA0LC_0LD1LG_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E B [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_13762_10 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_1LF1LE_1LA0LE_0LD1LG_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E B [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_13762_11 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_1LF1LE_1LA0LG_0LD0RE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E B [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_13762_12 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_1LG1LE_1LF0LC_1RB---_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E B [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13762_13 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RF_0RE1LD_0LA0LC_1RB0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13762_14 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RF_0RE1LD_0LF0LC_1RB0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
