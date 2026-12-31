(* SBC7_10495.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10495) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_10495_00 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD0LE_1RE0RF_1LC1LB_1RB---_1LG0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=0101 *)
Lemma sbc7_10495_01 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD0LE_1RE0RF_1LC1LB_1RE---_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=0101 *)
Lemma sbc7_10495_02 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD0LE_1RE0RF_1LC1LB_1RE---_1LG0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=0101 *)
Lemma sbc7_10495_03 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD0LE_1RE0RF_1LC1LB_1RG---_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=0101 *)
Lemma sbc7_10495_04 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD0LE_1RE0RF_1LC1LB_1RG---_1LG0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_10495_05 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD0LE_1RE1RF_1LC1LB_0LB---_1LG0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_10495_06 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD0LE_1RE1RF_1LC1LB_0LE---_1LG0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_10495_07 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD0LE_1RE1RF_1LC1LB_0LG---_1LG0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_10495_08 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD0LE_1RE1RF_1LC1LB_0RA---_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_10495_09 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD0LE_1RE1RF_1LC1LB_0RA---_1LG0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_10495_10 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD0LE_1RE1RF_1LC1LB_0RA---_1LG0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_10495_11 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD0LE_1RE1RF_1LC1LB_1LB---_1LG0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_10495_12 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD0LE_1RE1RF_1LC1LB_1LE---_1LG0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_10495_13 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD0LE_1RE1RF_1LC1LB_1LG---_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_10495_14 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD0LE_1RE1RF_1LC1LB_1LG---_1LG0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
