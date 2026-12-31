(* SBC7_18945.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18945) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18945_00 : ~halts (TM_from_str "1RB0RD_0LC1RE_1LD1RC_0LE0LC_0RA0RF_1RG---_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18945_01 : ~halts (TM_from_str "1RB0RD_0LC1RE_1LD1RC_0LE0LC_0RA0RF_1RG---_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18945_02 : ~halts (TM_from_str "1RB0RD_0LC1RE_1LD1RC_0LE0LC_0RF0RG_1RB0RD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18945_03 : ~halts (TM_from_str "1RB0RD_0LC1RE_1RD0LB_0RE1RE_1LC1RF_0RG0RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18945_04 : ~halts (TM_from_str "1RB0RD_0LC1RE_1RD0LB_0RE1RF_1LC---_0LB1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18945_05 : ~halts (TM_from_str "1RB0RD_0LC1RE_1RD0LB_0RE1RF_1LC---_1LC1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18945_06 : ~halts (TM_from_str "1RB0RD_0LC1RE_1RD0LB_0RE1RF_1LC---_1RB1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18945_07 : ~halts (TM_from_str "1RB0RD_0LC1RF_0LE0RD_1LB0RG_1RD1RF_0LD0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18945_08 : ~halts (TM_from_str "1RB0RD_0LC1RF_1LD1RC_0LE0LC_0RA1LB_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18945_09 : ~halts (TM_from_str "1RB0RD_0LC1RF_1LD1RC_0LF0LE_1LD1RE_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18945_10 : ~halts (TM_from_str "1RB0RD_0LC1RF_1LD1RC_0LF1LE_0RE0LC_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_18945_11 : ~halts (TM_from_str "1RB0RD_0LC1RF_1LG1LD_1LE0RF_1RB---_1RA1RC_1RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D C [0] [0] [0;1;0;1] [0] [1;0;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18945_12 : ~halts (TM_from_str "1RB0RD_0LC1RF_1RD0LB_0RE1RE_1LC1RG_1LC---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18945_13 : ~halts (TM_from_str "1RB0RD_0LC1RF_1RD0LB_0RE1RF_1LA---_1LC1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18945_14 : ~halts (TM_from_str "1RB0RD_0LC1RF_1RD0LB_0RE1RF_1LC---_1LC1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
