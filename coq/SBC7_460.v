(* SBC7_460.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 460) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_460_00 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0RE_0LE1LB_1RA0LF_1LD1LG_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_460_01 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0RE_0LE1LB_1RA0LF_1LD1LG_1LB1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_460_02 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1LA_0RE0LF_1RF0LF_0LG0RA_1LE1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_460_03 : ~halts (TM_from_str "1RB---_0RC0RD_1RD1LE_1LC1RB_1RF1LG_1LA0LG_1RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_460_04 : ~halts (TM_from_str "1RB---_0RC0RD_1RD1LF_1RE0RD_1LC1RG_0LE0LG_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_460_05 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LB_1LE0LB_1RG0LF_1LC0RA_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_460_06 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LD_1LE0LB_1RG0LF_1LC0RA_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_460_07 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LD_1LE1LB_1RG0LF_1LC0RA_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_460_08 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LD_1RE1LD_1RF0LG_0LE1RA_0RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_460_09 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0RF_1LE1RD_1RF0LC_0LG1RA_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_460_10 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RD_1RE0LG_0LG0RF_0RE0RA_1LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_460_11 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RF_0LE1LG_1RB0LF_1RA1LD_0RG1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_460_12 : ~halts (TM_from_str "1RB---_0RC0RE_1RD1RA_1LE0LF_1RC0LF_0RC1LG_0LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_460_13 : ~halts (TM_from_str "1RB---_0RC0RE_1RD1RA_1LE1LG_0RC0LF_1LG0RA_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_460_14 : ~halts (TM_from_str "1RB---_0RC0RF_0LD0LB_1LE1RG_1RB1LC_1RD0RF_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.
