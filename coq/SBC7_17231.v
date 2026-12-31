(* SBC7_17231.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17231) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17231_00 : ~halts (TM_from_str "1RB1RG_0LB1RC_0RD0LD_1LE0RA_0LF---_1LC1LF_0LC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17231_01 : ~halts (TM_from_str "1RB1RG_0LB1RC_0RD0RA_1RE0LF_0LD1RA_1LD1RF_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17231_02 : ~halts (TM_from_str "1RB1RG_0LB1RC_0RD0RA_1RE0LF_0LF1RA_1LD1RF_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17231_03 : ~halts (TM_from_str "1RB1RG_0LB1RC_0RD0RA_1RE0LF_1LD1RA_1LD1RE_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17231_04 : ~halts (TM_from_str "1RB1RG_0LB1RC_0RD0RA_1RE0LF_1LD1RA_1LD1RF_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17231_05 : ~halts (TM_from_str "1RB1RG_0LB1RC_1RD---_0LE0RA_0RC1RF_1LG0LD_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17231_06 : ~halts (TM_from_str "1RB1RG_0LB1RC_1RD---_0LE0RA_0RG1RF_1LG0LD_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17231_07 : ~halts (TM_from_str "1RB1RG_0LB1RC_1RD0LF_0LE0RA_0RC1RF_1LC0LD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17231_08 : ~halts (TM_from_str "1RB1RG_0LB1RC_1RD0LF_0LE0RA_0RC1RF_1LC0LD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17231_09 : ~halts (TM_from_str "1RB1RG_0LB1RC_1RD0LF_0LE0RA_0RC1RF_1LC0LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17231_10 : ~halts (TM_from_str "1RB1RG_0LB1RC_1RD0LF_0LE0RA_0RC1RF_1LC0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17231_11 : ~halts (TM_from_str "1RB1RG_0LB1RC_1RD0LF_0LE0RA_0RC1RF_1LC0LD_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17231_12 : ~halts (TM_from_str "1RB1RG_0LB1RC_1RD0LF_0LE0RA_0RC1RF_1LC0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17231_13 : ~halts (TM_from_str "1RB1RG_0LB1RC_1RD0LF_0LE0RA_0RC1RF_1LC0LD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17231_14 : ~halts (TM_from_str "1RB1RG_0LB1RC_1RD0LF_0LE0RA_0RG1RF_1LC0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
