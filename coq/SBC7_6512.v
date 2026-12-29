(* SBC7_6512.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6512) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6512_00 : ~halts (TM_from_str "1RB0RG_0LC0RA_1RD0LD_0RE1LB_1LF1RC_0RD---_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6512_01 : ~halts (TM_from_str "1RB0RG_0LC0RA_1RD0LD_0RE1LB_1LF1RC_0RF1LB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_6512_02 : ~halts (TM_from_str "1RB0RG_0LC0RA_1RD1RC_0RE1LB_0LF0LD_1LG---_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6512_03 : ~halts (TM_from_str "1RB0RG_0LC0RA_1RD1RC_1RE0LF_0LD---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6512_04 : ~halts (TM_from_str "1RB0RG_0LC0RA_1RD1RC_1RE0LF_0LD1RB_0LC1LF_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6512_05 : ~halts (TM_from_str "1RB0RG_0LC0RA_1RF0LD_0RE1LB_1LB1RC_0RE1LB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6512_06 : ~halts (TM_from_str "1RB0RG_0LC0RA_1RF0RD_0LE---_1LB1RC_0RE1LA_0LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_6512_07 : ~halts (TM_from_str "1RB0RG_0LC0RB_0RD1LD_0RE0LG_1RF0LE_1RA---_1LB0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_6512_08 : ~halts (TM_from_str "1RB0RG_0LC0RB_0RD1LD_0RE0LG_1RF0LE_1RA---_1LB1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_6512_09 : ~halts (TM_from_str "1RB0RG_0LC0RB_0RD1LD_1RE0LF_1LF1RA_1LB0RF_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_6512_10 : ~halts (TM_from_str "1RB0RG_0LC0RB_0RE1LD_0LE0LG_1RF---_1LA1RA_1LB0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_6512_11 : ~halts (TM_from_str "1RB0RG_0LC0RB_0RE1LD_0LE0LG_1RF---_1LG1RA_1LB0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_6512_12 : ~halts (TM_from_str "1RB0RG_0LC0RB_0RE1LD_1LE0LG_1RF---_1LA1RA_1LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_6512_13 : ~halts (TM_from_str "1RB0RG_0LC0RB_0RE1LD_1LE0LG_1RF---_1LA1RA_1LB0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_6512_14 : ~halts (TM_from_str "1RB0RG_0LC0RB_0RE1LD_1LE0LG_1RF---_1LG1RA_1LB0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
