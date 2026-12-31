(* SBC7_18487.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18487) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18487_00 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RA_0LE0LD_0RF1RC_1LB1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18487_01 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RA_0LE0LD_0RF1RG_1LB0RA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18487_02 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RA_0LE0LD_0RF1RG_1LB0RA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18487_03 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RA_1RE0LD_0LF0RB_1LG1LD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18487_04 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RA_1RE0LD_0LF0RG_1LB1LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18487_05 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RD_1RB0LE_0LF1RG_0RB1RC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=0000 d1a=01 *)
Lemma sbc7_18487_06 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RF_0LB0LC_0RF---_0RG0LC_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F B [0] [0] [0;1] [0] [1;0;0;0] [0;0;0;0] [0;1;0;1] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_18487_07 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RF_0LG0LC_0RB---_1RE0LC_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B E [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_18487_08 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RF_0LG0LC_0RB---_1RE0LC_1LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B E [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_18487_09 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RF_0LG0LC_0RB---_1RE0LG_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B E [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_18487_10 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RF_0LG0LC_0RB---_1RE0LG_1LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B E [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18487_11 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RF_0LG0LC_0RB---_1RE1RD_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18487_12 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RF_0LG0LC_0RB---_1RE1RD_1LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_18487_13 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RG_1LF0LC_1RC---_0LC0RB_1RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18487_14 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RG_1RE1LD_1RC0LF_---1LA_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
