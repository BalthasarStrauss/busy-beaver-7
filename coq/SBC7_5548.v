(* SBC7_5548.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5548) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5548_00 : ~halts (TM_from_str "1RB0RD_0RC0LC_1RD0LF_0RE1LG_1LB1RC_1RE1LB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101110 d1=100100 d1a=1 *)
Lemma sbc7_5548_01 : ~halts (TM_from_str "1RB0RD_0RC0LD_0LC0RD_1LE0RG_0LF1LF_1RF0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5548_02 : ~halts (TM_from_str "1RB0RD_0RC0LD_0LD---_0RE1LF_1LA0RG_1RE1LA_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5548_03 : ~halts (TM_from_str "1RB0RD_0RC0LD_0LD---_0RE1LF_1LA0RG_1RE1LA_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5548_04 : ~halts (TM_from_str "1RB0RD_0RC0LD_0LD---_0RE1LF_1LA0RG_1RE1LA_1RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5548_05 : ~halts (TM_from_str "1RB0RD_0RC0LD_0LD---_1LE0LG_1RF0LD_1RA0RF_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5548_06 : ~halts (TM_from_str "1RB0RD_0RC0LD_0LD---_1LE0LG_1RF0LD_1RA0RF_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5548_07 : ~halts (TM_from_str "1RB0RD_0RC0LD_0LD---_1RE1LG_1RF0RE_1LD1RA_0LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5548_08 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LA---_0RF1LE_1RF1LA_0LB0RG_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5548_09 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LA---_0RF1LE_1RF1LA_0LB0RG_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5548_10 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LA---_0RF1LE_1RF1LA_0LB0RG_1RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5548_11 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LA---_0RF1LE_1RF1LA_0LB0RG_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5548_12 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LA---_0RF1LE_1RF1LA_1LA0RG_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5548_13 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LA---_0RF1LE_1RF1LA_1LA0RG_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5548_14 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LA---_0RF1LE_1RF1LA_1LA0RG_1RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
