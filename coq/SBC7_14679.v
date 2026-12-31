(* SBC7_14679.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14679) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111000 d1=111010 d1a=- *)
Lemma sbc7_14679_00 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RA0LD_0LE---_1RC1RF_0LG0RF_0LB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A B [0] [0] [1;0;0] [0] [1;1;1;0;0;0] [1;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_14679_01 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RA0LD_0LE---_1RF1LG_0RA0LF_1LB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_14679_02 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RA0LD_0LE0LC_1RF0LG_0RA---_1RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_14679_03 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RA0LD_0LE1LG_1RC0LF_0LC1LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14679_04 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RB0LD_1LB---_0RA0LF_1RC1LG_0LF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14679_05 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RD1LD_1LA0RG_0RF0RB_0LB---_0LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14679_06 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RD1LD_1LA0RG_0RF0RB_0LB---_1LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14679_07 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RF0LD_0RE0LD_0LF1LA_1LD0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_14679_08 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RG0LD_0LE---_1RF1LG_0RA0LF_0LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C E [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14679_09 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RG1LD_1LA0LB_0RF0RB_1RA0LB_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14679_10 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RG1LD_1LA0LB_0RF0RB_1RA1RC_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14679_11 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RG1LD_1LA0RF_0RF0RB_1RA0LB_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14679_12 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RG1LD_1LA1LE_0RF0RB_1RA0LB_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_14679_13 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RA0LD_0LE0LB_1LF0LB_0RA0RG_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [0] [1;0;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_14679_14 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RA0LD_0LE1RD_1LF0LB_0RA0RG_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [0] [1;0;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.
