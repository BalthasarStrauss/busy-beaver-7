(* SBC7_20196.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20196) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20196_00 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RF_1RD0RA_0LD1LC_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20196_01 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RF_1RD0RA_0LD1LC_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20196_02 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0RF_1RA0RB_0RD0RA_0LB1LG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20196_03 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0RF_1RA0RB_0RD0RA_0LG1LF_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20196_04 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD1LF_1RA0RB_0RD0RA_0RF0LG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20196_05 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD1LF_1RA0RB_0RD0RA_0RG---_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20196_06 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD1LF_1RA0RB_0RD0RA_0RG---_0LB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20196_07 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD1LG_1RA0RB_0RF0RA_1RA0LB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20196_08 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD1RF_1RA0RB_0RD0RA_0LB1LG_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20196_09 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LG_1RA1LD_0RF0RA_0LC0LB_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20196_10 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LG_1RA1LD_0RF0RA_1RA0LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_20196_11 : ~halts (TM_from_str "1RB1RE_0LB1RC_0RD1LE_1LE1RA_0LF1RG_1LC0LC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_20196_12 : ~halts (TM_from_str "1RB1RE_0LB1RC_0RD1LE_1LE1RA_0LF1RG_1RB0LC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A C [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_20196_13 : ~halts (TM_from_str "1RB1RE_0LB1RC_0RD1LE_1LE1RA_0LF1RG_1RB0LC_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_20196_14 : ~halts (TM_from_str "1RB1RE_0LB1RC_0RD1LE_1LE1RA_0LF1RG_1RC0LC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
