(* SBC7_18053.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18053) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18053_00 : ~halts (TM_from_str "1RB---_1LC0RE_0LF1LD_0RB0RA_1RF0LD_1LG1RD_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D E [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18053_01 : ~halts (TM_from_str "1RB---_1LC0RE_0RA0LD_1LE0LG_1RF0LD_0LF1RA_1LC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18053_02 : ~halts (TM_from_str "1RB---_1LC0RE_0RA0LD_1LE0LG_1RF0LD_0LF1RA_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18053_03 : ~halts (TM_from_str "1RB---_1LC0RE_0RB1LD_1RB0LF_1RG1RA_1LD0LF_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D E C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18053_04 : ~halts (TM_from_str "1RB---_1LC0RE_0RG0LD_1LA0LB_1RF1RA_1RB1RF_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18053_05 : ~halts (TM_from_str "1RB---_1LC0RE_0RG0LD_1LE0RA_0RF0LD_1RD0LB_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_18053_06 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LD_1RE1LB_1RC1RF_1RB0RG_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18053_07 : ~halts (TM_from_str "1RB---_1LC0RE_1RE0LD_0LB1RB_0RG1RF_1RA0RC_1RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18053_08 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LC_1RE0LE_0RA1RF_0RG0LD_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18053_09 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LC_1RE0LE_0RA1RF_0RG1RA_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_18053_10 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0LD_1LC0RA_1RA0LB_1RG0LB_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_18053_11 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0LD_1LC0RA_1RA0LB_1RG0LD_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18053_12 : ~halts (TM_from_str "1RB---_1LC0RF_0LF0LD_1LE0RG_1RF1RG_1RC0LE_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18053_13 : ~halts (TM_from_str "1RB---_1LC0RF_0RA0LD_0LE1RE_1RC0LC_0RG1RE_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18053_14 : ~halts (TM_from_str "1RB---_1LC0RF_0RE0LD_1LC0RA_1RG1LF_0LC0LC_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
