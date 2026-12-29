(* SBC7_4252.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4252) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4252_00 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RD_0LE0RE_1LA1RG_1LD0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4252_01 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RD_0LE1RG_1LA---_1LD0RG_0RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4252_02 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RD_1LE0RA_1LA0RG_1LE0LD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4252_03 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RD_1LE0RA_1LA0RG_1LE0LF_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_4252_04 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RD_1LE0RA_1LA1RC_0LC0LD_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_4252_05 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RD_1LE0RA_1LA1RC_1LE0LD_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_4252_06 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RD_1LE0RF_1LA0RG_0LC0LD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;1;0;1;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_4252_07 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RD_1LE0RF_1LA1RG_0LC0LD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;1;0;1;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_4252_08 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RE_1LE0RA_0LA1RB_0RA0LD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_4252_09 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RE_1LE0RA_0LA1RB_1LC0LD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4252_10 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1LA_0LE0RB_1LA---_1LD0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4252_11 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1LA_0LE0RE_1LA1RG_1LD0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4252_12 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1LB_0LE0RB_1LA---_1LD0RG_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4252_13 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1LB_0LE0RB_1LA---_1LD0RG_0RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4252_14 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1LF_0LE0RB_1LA---_1LD0RG_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
