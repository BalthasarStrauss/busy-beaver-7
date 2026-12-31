(* SBC7_10603.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10603) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10603_00 : ~halts (TM_from_str "1RB1RB_0LC---_0LE0LD_1RE1LC_1RF0LF_1RG0RC_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10603_01 : ~halts (TM_from_str "1RB1RB_0LC---_0LE0LD_1RE1LC_1RF0LF_1RG1RF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10603_02 : ~halts (TM_from_str "1RB1RB_0LC---_0LE0LD_1RE1LC_1RF1RG_1RG0RC_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10603_03 : ~halts (TM_from_str "1RB1RB_0LC---_0LE0LD_1RE1LC_1RF1RG_1RG1RF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10603_04 : ~halts (TM_from_str "1RB1RB_0LC---_0LF0LD_0RE1LC_1RA1RF_1RG1LC_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10603_05 : ~halts (TM_from_str "1RB1RB_0LC---_0LF0LD_0RE1RC_1RA1RF_1RG1LC_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10603_06 : ~halts (TM_from_str "1RB1RB_0LC---_0LF0RD_0RE1LG_1LC1RF_1RD0LD_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_10603_07 : ~halts (TM_from_str "1RB1RB_0LC---_0RA0LD_1LE0RG_1RF0LG_1RD0RF_1RF1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10603_08 : ~halts (TM_from_str "1RB1RB_0LC---_0RD1LD_0LE0RF_1RF1LD_0RG0LA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10603_09 : ~halts (TM_from_str "1RB1RB_0LC---_0RD1LD_0LE0RF_1RF1RB_0RG0LA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10603_10 : ~halts (TM_from_str "1RB1RB_0LC---_0RD1RD_0LE0RF_1RF1LD_0RG0LA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_10603_11 : ~halts (TM_from_str "1RB1RB_0LC---_0RE0LD_1RC1LG_0RF0RC_1LG1RD_0LA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10603_12 : ~halts (TM_from_str "1RB1RB_0LC---_0RE0LD_1RC1LG_0RF0RC_1RA1RD_0LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10603_13 : ~halts (TM_from_str "1RB1RB_0LC---_0RE0LD_1RC1LG_0RF0RC_1RA1RD_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10603_14 : ~halts (TM_from_str "1RB1RB_0LC---_0RE0LD_1RC1LG_0RF0RC_1RA1RD_0LA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
