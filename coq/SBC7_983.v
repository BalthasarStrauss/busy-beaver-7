(* SBC7_983.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 983) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_983_00 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0RC_0RG1LE_1LB0LF_1LC1RA_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_983_01 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0RC_0RG1LE_1LG0LF_1LC1RA_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_983_02 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0RC_0RG1LE_1LG0LF_1LC1RA_1RE0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0011 d1a=001 *)
Lemma sbc7_983_03 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0RG_0RA1LE_1LB0LF_1LC1RA_1RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;0;1;1] [0;1;0;1] [0;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0011 d1a=001 *)
Lemma sbc7_983_04 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0RG_0RD1LE_1LB0LF_1LC1RA_1RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;0;1;1] [0;1;0;1] [0;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0011 d1a=001 *)
Lemma sbc7_983_05 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0RG_0RE1LE_1LB0LF_1LC1RA_1RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;0;1;1] [0;1;0;1] [0;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0011 d1a=001 *)
Lemma sbc7_983_06 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0RG_1LA1LE_1LB0LF_1LC1RA_1RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;0;1;1] [0;1;0;1] [0;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0011 d1a=001 *)
Lemma sbc7_983_07 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0RG_1LE0RC_1LB0LF_1LC1RA_1RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;0;1;1] [0;1;0;1] [0;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0011 d1a=001 *)
Lemma sbc7_983_08 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0RG_1LE1LE_1LB0LF_1LC1RA_1RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;0;1;1] [0;1;0;1] [0;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0011 d1a=001 *)
Lemma sbc7_983_09 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0RG_1RB1LE_1LB0LF_1LC1RA_1RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;0;1;1] [0;1;0;1] [0;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0011 d1a=001 *)
Lemma sbc7_983_10 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0RG_1RC1LE_1LB0LF_1LC1RA_1RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;0;1;1] [0;1;0;1] [0;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_983_11 : ~halts (TM_from_str "1RB---_1RC0RF_0LD1LD_1LF1RE_0RC1RG_0LG0LD_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_983_12 : ~halts (TM_from_str "1RB---_1RC0RF_0LD1LD_1LF1RE_1LF1RG_0LG0LD_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_983_13 : ~halts (TM_from_str "1RB---_1RC0RF_0LD1RG_---1RE_1LF1RC_0LG0LE_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_983_14 : ~halts (TM_from_str "1RB---_1RC0RF_0LD1RG_0LD1RE_1LF1RD_0LG0LE_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
