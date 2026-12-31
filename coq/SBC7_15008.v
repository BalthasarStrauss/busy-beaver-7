(* SBC7_15008.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15008) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15008_00 : ~halts (TM_from_str "1RB0RF_0RC1RB_1LD0RA_0LE0LB_1RF0LD_1RG---_0LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15008_01 : ~halts (TM_from_str "1RB0RF_0RC1RC_0RD0RB_0RE0LE_1LF0RF_1LC1LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A B C [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15008_02 : ~halts (TM_from_str "1RB0RF_0RC1RC_0RD0RB_0RE0LE_1LF1RE_1LC1LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15008_03 : ~halts (TM_from_str "1RB0RF_0RC1RC_0RD0RB_0RE0LE_1LF1RF_1LC1LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15008_04 : ~halts (TM_from_str "1RB0RF_0RC1RC_0RD0RB_0RE0LE_1LF1RG_1LC1LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_15008_05 : ~halts (TM_from_str "1RB0RF_0RC1RC_0RD0RE_0LE1LG_1LF---_0LG1RC_0RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F C [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15008_06 : ~halts (TM_from_str "1RB0RF_0RC1RD_0LD---_1LE1RF_1RD0LB_1LD1RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15008_07 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA0RG_0LE0RB_1LF1RE_---1LC_0LC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15008_08 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RG_0RE0RB_1RF---_1LC1LC_1LF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15008_09 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD1RE_0LE---_1RF0LB_0LA0LG_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15008_10 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD1RE_0LE0RA_1RF0LB_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15008_11 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD1RE_0LE0RG_1RF0LB_0LA0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15008_12 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD1RE_0LE0RG_1RF0LB_0LA1LD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15008_13 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD1RF_0LE0RG_1RB0LB_0RD1LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15008_14 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LD1RG_0LE---_1RF0LB_0LA0RB_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
