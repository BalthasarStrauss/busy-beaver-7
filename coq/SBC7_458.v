(* SBC7_458.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 458) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_458_00 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0RB_1RE1RA_0LF0LB_0LG1LB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_458_01 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0RF_1LB1RF_1LC1LB_1RG1LA_1LB1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=101010 d1a=1 *)
Lemma sbc7_458_02 : ~halts (TM_from_str "1RB---_0RC0LF_1LB0LD_1LE1LA_1RF0LC_1RG0RE_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=111111 d1a=1111 *)
Lemma sbc7_458_03 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RD_0LE1RG_1LG1LF_1LA0LB_1RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_458_04 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RF_0LE1RC_1LB0LC_0RB0RG_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_458_05 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0LF_1RE1RC_1LC0RB_1LA1LE_1LC0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_458_06 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0RB_1LE0RG_1RC0LF_0LG1RA_1RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_458_07 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0RG_0LE0LE_1RG1LF_0LD0RB_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_458_08 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1RE_1LE0RB_1LB0LF_0LD1RG_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;0] [0;0;1;0] [0;0;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_458_09 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RE_0RE1LF_1RG1LF_0LG0LD_1RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_458_10 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RE_1RE1RF_1RG1LF_0LG0LD_1RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_458_11 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RF_0LE0LG_1RB0LF_1RA1LD_1RG0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_458_12 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RF_0LE0LG_1RB0LF_1RE1LD_0RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_458_13 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RF_0LE0LG_1RB0LF_1RE1LD_1RF0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_458_14 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RF_0LE0LG_1RB0LF_1RE1LD_1RG0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.
