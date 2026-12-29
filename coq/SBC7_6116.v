(* SBC7_6116.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6116) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6116_00 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RF0LD_0RE1LB_1LB1RG_0RE---_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6116_01 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RF0LD_0RE1LB_1LB1RG_0RE---_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6116_02 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RF0LD_0RE1LB_1LB1RG_0RE---_1RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6116_03 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RF0LD_0RE1RB_1LB1RC_0RE0LG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6116_04 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RF0LD_0RE1RB_1LB1RC_0RE0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6116_05 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RF0LD_0RE1RD_1LB---_0RG1LB_0LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6116_06 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RF0LD_1RE1RD_1LA---_0RG1LB_0LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_6116_07 : ~halts (TM_from_str "1RB0RF_0LC0RB_0RD1LD_1RE0LF_1LA0LF_1LB1RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_6116_08 : ~halts (TM_from_str "1RB0RF_0LC0RB_0RD1LD_1RE0LF_1LA1RA_1LB0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_6116_09 : ~halts (TM_from_str "1RB0RF_0LC0RB_0RD1LD_1RE0LF_1LA1RA_1LB0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_6116_10 : ~halts (TM_from_str "1RB0RF_0LC0RB_0RD1LD_1RE0LF_1LA1RA_1LB1LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_6116_11 : ~halts (TM_from_str "1RB0RF_0LC0RB_0RD1LD_1RE0LF_1LA1RA_1LB1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_6116_12 : ~halts (TM_from_str "1RB0RF_0LC0RB_0RD1LD_1RE0LF_1LA1RA_1LB1RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_6116_13 : ~halts (TM_from_str "1RB0RF_0LC0RB_0RD1LD_1RE0LF_1LF1RA_1LB1LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_6116_14 : ~halts (TM_from_str "1RB0RF_0LC0RB_0RE1LD_1LA0LF_1LC1RD_1LB1RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
