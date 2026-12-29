(* SBC7_462.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 462) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_462_00 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0RE_1RE1LC_0RF0LF_1LG1RB_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_462_01 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0RE_1RE1LC_0RF1LA_1LC1RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_462_02 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0RE_1RE1RF_0RF0LF_1LC1RB_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_462_03 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0RE_1RE1RF_0RF0LF_1LC1RB_0LB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_462_04 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0RE_1RE1RF_0RF0LF_1LC1RB_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_462_05 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0RE_1RE1RF_0RF0LF_1LC1RB_0LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_462_06 : ~halts (TM_from_str "1RB---_0RC0RG_0LD1LA_0LE0RA_1LF1RE_1RD0LD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_462_07 : ~halts (TM_from_str "1RB---_0RC0RG_0LD1LA_1LE1RD_1RF0LF_0LD0RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_462_08 : ~halts (TM_from_str "1RB---_0RC0RG_0LD1LA_1RE1RF_0LF0RA_1LD1LG_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_462_09 : ~halts (TM_from_str "1RB---_0RC0RG_0LD1LD_1LE0LB_0RF0LC_1RB1RF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_462_10 : ~halts (TM_from_str "1RB---_0RC0RG_0LD1LD_1LE0LB_1RB0RF_0RB1LC_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_462_11 : ~halts (TM_from_str "1RB---_0RC0RG_0LD1LD_1LE0LD_1RB0RF_0RB1LC_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_462_12 : ~halts (TM_from_str "1RB---_0RC0RG_0LD1RA_1LE0LB_1RC1RF_0RD1LF_1RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_462_13 : ~halts (TM_from_str "1RB---_0RC0RG_0RD0LA_0LE1LF_1LF0LC_1RB0LG_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_0LD0RA_0RE1RF_1RF0RC_1LB0RG_1RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_462_14 : ~halts (TM_from_str "1RB---_0RC0RG_0RD0LA_1RE0LE_0LF0RA_1LD1RF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
