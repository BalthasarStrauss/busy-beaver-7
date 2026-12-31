(* SBC7_18830.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18830) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18830_00 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1RA1LF_1RA0LB_0RF0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18830_01 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1RA1LF_1RA0LG_0RE0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18830_02 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1RA1LF_1RA0LG_0RF0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18830_03 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1RA1LF_1RA1LF_0RF0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_18830_04 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA1LD_0RE1RB_0RF0LB_0LB0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_18830_05 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA1LD_0RE1RB_0RF0LB_1LD0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18830_06 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RB0LD_1RA1RF_1LB1RD_0LG---_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A D [0] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18830_07 : ~halts (TM_from_str "1RB0RA_1LC0RF_---0LD_1LE0LB_1RA0LD_0RG0LB_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18830_08 : ~halts (TM_from_str "1RB0RA_1LC0RF_---0LD_1LE0LB_1RA0LD_0RG0LD_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18830_09 : ~halts (TM_from_str "1RB0RA_1LC0RF_---0LD_1LE0LB_1RA0LD_0RG1RG_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18830_10 : ~halts (TM_from_str "1RB0RA_1LC0RF_---0LD_1LE0LB_1RA0LD_1RG1RA_1RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18830_11 : ~halts (TM_from_str "1RB0RA_1LC0RF_---1RD_1LE0LC_0RC0LF_1RA1LG_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18830_12 : ~halts (TM_from_str "1RB0RA_1LC0RF_---1RD_1LE0LC_1RA0LF_1RA1LG_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18830_13 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LG0LD_0RE1LD_0LF0LB_1RA1LD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_18830_14 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LE0LD_0LC---_1RF0LG_1LB0RG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.
