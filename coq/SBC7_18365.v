(* SBC7_18365.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18365) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18365_00 : ~halts (TM_from_str "1RB0LC_0RC0RD_1RD1LF_0RE1LG_1LF1RC_0LC1RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18365_01 : ~halts (TM_from_str "1RB0LC_0RC0RD_1RD1LF_1RE0LG_1LA0RC_0RF0LE_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18365_02 : ~halts (TM_from_str "1RB0LC_0RC0RD_1RD1LF_1RE0RD_1LA0RC_0RF0LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18365_03 : ~halts (TM_from_str "1RB0LC_0RC0RD_1RD1LF_1RE0RG_1LA0RC_0RF0LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18365_04 : ~halts (TM_from_str "1RB0LC_0RC0RD_1RD1LF_1RE1LG_1LA0RC_0RF0LE_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18365_05 : ~halts (TM_from_str "1RB0LC_0RC0RD_1RD1LF_1RE1RG_1LA0RC_0RF0LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18365_06 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LD_1LA0RB_1RA0RF_1LA0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B E [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18365_07 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LD_1LA0RB_1RA0RF_1LG0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B E [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18365_08 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LD_1LA0RD_1RA0RF_0RC0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B C [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18365_09 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LD_1LA0RF_1RA1RC_1LA0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B E [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18365_10 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LD_1LA0RF_1RA1RC_1LG0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B E [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18365_11 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LD_1LA0RG_1RA0RF_0RC0RA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B C [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18365_12 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LD_1LA0RG_1RA0RF_1LA0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B E [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18365_13 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LD_1LA1RG_1RA0RF_1LA0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B E [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18365_14 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1LF_1LA0RB_1RA0RF_1LA0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B E [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.
