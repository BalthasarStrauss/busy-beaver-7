(* SBC7_5768.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5768) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_5768_00 : ~halts (TM_from_str "1RB0RE_0LC1RD_1LD1LA_1RE1RF_0LD1LB_0RB1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_5768_01 : ~halts (TM_from_str "1RB0RE_0LC1RD_1LD1LA_1RE1RF_0LE1LB_0RB0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_5768_02 : ~halts (TM_from_str "1RB0RE_0LC1RD_1LD1LA_1RE1RF_0LE1LB_0RB1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_5768_03 : ~halts (TM_from_str "1RB0RE_0LC1RD_1LD1LA_1RE1RF_0RB1LB_0RB0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_5768_04 : ~halts (TM_from_str "1RB0RE_0LC1RD_1LD1LA_1RE1RF_0RB1LB_0RB1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_5768_05 : ~halts (TM_from_str "1RB0RE_0LC1RD_1LD1LA_1RE1RF_1LD1LB_0RB0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_5768_06 : ~halts (TM_from_str "1RB0RE_0LC1RD_1LD1LA_1RE1RF_1LD1LB_0RB1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_5768_07 : ~halts (TM_from_str "1RB0RE_0LC1RD_1LD1LA_1RE1RF_1LE1LB_0RB0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_5768_08 : ~halts (TM_from_str "1RB0RE_0LC1RD_1LD1LA_1RE1RF_1LE1LB_0RB1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_5768_09 : ~halts (TM_from_str "1RB0RE_0LC1RD_1LD1LA_1RE1RF_1RA1LB_0RB0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_5768_10 : ~halts (TM_from_str "1RB0RE_0LC1RD_1LD1LA_1RE1RF_1RA1LB_0RB1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_5768_11 : ~halts (TM_from_str "1RB0RE_0LC1RD_1LD1LA_1RE1RG_0RF1LB_1LB---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_5768_12 : ~halts (TM_from_str "1RB0RE_0LC1RD_1LD1LA_1RE1RG_1RF1LB_1LA---_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_5768_13 : ~halts (TM_from_str "1RB0RE_0LC1RE_---1LD_0LE0LA_1RF0RG_0LF0RA_1LD1LB") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_5768_14 : ~halts (TM_from_str "1RB0RE_0LC1RE_1LE1LD_1LB1RA_0RD0LF_0RG1LB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
