(* SBC7_5136.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5136) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=001101 d1a=001 *)
Lemma sbc7_5136_00 : ~halts (TM_from_str "1RB0RC_0LC---_0RD1RD_1LE1RG_1RA1LF_0LD0LB_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5136_01 : ~halts (TM_from_str "1RB0RC_0LC---_0RE0LD_1RC1LF_1LF1RG_0LD1LF_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5136_02 : ~halts (TM_from_str "1RB0RC_0LC---_0RE0LD_1RC1LF_1RF1RG_0LD1LF_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5136_03 : ~halts (TM_from_str "1RB0RC_0LC---_0RE0LD_1RC1LG_0RF0RA_1LG1RD_0LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5136_04 : ~halts (TM_from_str "1RB0RC_0LC---_0RE0RD_1RC1RA_1RF0LG_0LE1RD_1LE1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5136_05 : ~halts (TM_from_str "1RB0RC_0LC---_0RE1LD_0RA0LF_1LF0RG_1RC1LE_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=101101 d1a=- *)
Lemma sbc7_5136_06 : ~halts (TM_from_str "1RB0RC_0LC---_0RE1RD_1RC0LF_1RF1RA_1LG1LG_0LD1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5136_07 : ~halts (TM_from_str "1RB0RC_0LC---_0RF0LD_1LE1LD_1RF0LD_0RG0RG_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5136_08 : ~halts (TM_from_str "1RB0RC_0LC---_0RF0LD_1LE1LD_1RF0LD_1LC0RG_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5136_09 : ~halts (TM_from_str "1RB0RC_0LC---_0RF0LD_1LE1LD_1RF0LD_1LE0RG_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5136_10 : ~halts (TM_from_str "1RB0RC_0LC---_0RF0LD_1LE1LF_1RF0LD_1LE0RG_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5136_11 : ~halts (TM_from_str "1RB0RC_0LC---_0RF1LD_0LE0RA_1RC0LC_1LD1RG_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5136_12 : ~halts (TM_from_str "1RB0RC_0LC---_0RF1LD_0LE0RA_1RC0LC_1LD1RG_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5136_13 : ~halts (TM_from_str "1RB0RC_0LC---_0RF1LD_0LE0RF_1RF1RB_0RG0LA_1LB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5136_14 : ~halts (TM_from_str "1RB0RC_0LC---_0RF1LD_0LE1LE_1RF1RB_0RG0LA_1LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
