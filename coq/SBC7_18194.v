(* SBC7_18194.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18194) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18194_00 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_1RE1LF_1RB0RA_0RF0LB_0LE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18194_01 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_1RE1LF_1RB0RA_0RF0LB_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1011 *)
Lemma sbc7_18194_02 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_1RE1LF_1RB0RA_0RF0LB_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18194_03 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_1RE1LF_1RB0RA_0RF0LB_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18194_04 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_1RE1LF_1RB0RA_0RF0LB_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18194_05 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_1RE1LF_1RB0RA_0RF0LB_1LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18194_06 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_1RE1LF_1RB0RA_0RF0LB_1LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18194_07 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_1RE1LF_1RB0RA_0RF0LB_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1011 *)
Lemma sbc7_18194_08 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_1RE1LF_1RB0RA_0RF0LB_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18194_09 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_1RE1LF_1RB0RA_0RF0LB_1RE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18194_10 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_1RE1LF_1RB0RA_0RF0LG_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18194_11 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_1RE1LF_1RB0RA_0RF0LG_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18194_12 : ~halts (TM_from_str "1RB---_1LC0RD_1LD0LD_1RE0LF_1RB0RA_0LG1RC_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18194_13 : ~halts (TM_from_str "1RB---_1LC0RD_1LD0LD_1RE0LF_1RB0RA_0LG1RC_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18194_14 : ~halts (TM_from_str "1RB---_1LC0RD_1LD0LD_1RE0LF_1RB0RA_0LG1RC_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.
