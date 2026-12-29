(* SBC7_4638.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4638) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4638_00 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1RD_0LE0LE_1RA1LC_1RG1RE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4638_01 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1RD_0LE0LE_1RA1LC_1RG1RE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4638_02 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1RD_0LE0LE_1RA1LC_1RG1RE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4638_03 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1RD_0LE0LE_1RA1LC_1RG1RE_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4638_04 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1RD_0LE0LE_1RA1LC_1RG1RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4638_05 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1RD_0LE0LG_1RA1LC_0LB1RE_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1001 d1a=- *)
Lemma sbc7_4638_06 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1RG_0LE---_1LC1LF_0LA0LC_0RB1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1001 d1a=- *)
Lemma sbc7_4638_07 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1RG_0LE---_1LG1LF_0LA0LC_0RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4638_08 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1RG_0LE0LE_1RA1LC_0RA1RE_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4638_09 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1RG_0LE0LE_1RA1LC_1LE1RE_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4638_10 : ~halts (TM_from_str "1RB0RA_0RC0RF_1RD0LB_0LE---_1RA0LF_1LE0LG_0RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4638_11 : ~halts (TM_from_str "1RB0RA_0RC0RF_1RD0LC_0LE---_1RA0LF_1LE0LG_0RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4638_12 : ~halts (TM_from_str "1RB0RA_0RC0RF_1RD0LF_0LE---_1RA0LF_1LE0LG_0RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4638_13 : ~halts (TM_from_str "1RB0RA_0RC0RF_1RD0LF_1RE0LA_1LC---_1LG0LE_1RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4638_14 : ~halts (TM_from_str "1RB0RA_0RC0RF_1RD1RD_0LE---_1RA0LF_1LE0LG_0RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
