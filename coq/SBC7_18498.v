(* SBC7_18498.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18498) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18498_00 : ~halts (TM_from_str "1RB0LD_1RC1LF_0RD1LG_1LE1RB_0LB0RC_0LB0RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18498_01 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RD_1RB1LE_0RE0LC_---1RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18498_02 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RD_1RB1LE_0RE0LC_---1RG_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18498_03 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RD_1RB1LE_0RE0LC_1RC1RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18498_04 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RD_1RB1LE_0RE0LF_1LA1RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18498_05 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RD_1RG1LE_0RE0LC_---1RG_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18498_06 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LD0RA_0RE0LD_0LC1LB_0RC1RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18498_07 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD0RC_1LE0RB_0LG0LB_0RA0LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18498_08 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD0RC_1LE0RB_0LG0LB_0RA1LF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18498_09 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD0RC_1LE0RB_1LG0LB_0RA0LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18498_10 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD0RC_1LE0RB_1LG0LB_0RF0LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18498_11 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD0RC_1LE0RB_1RC0LB_0RA0LG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18498_12 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD0RC_1LE0RB_1RC0LB_0RA1LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18498_13 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD0RC_1LE0RB_1RC0LB_0RA1LG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18498_14 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD0RG_1LE0RB_1RC0LB_0RA0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
