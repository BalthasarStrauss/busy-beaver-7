(* SBC7_10604.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10604) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10604_00 : ~halts (TM_from_str "1RB1RB_0LC---_0RE0LD_1RC1LG_0RF0RC_1RA1RD_0LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10604_01 : ~halts (TM_from_str "1RB1RB_0LC---_0RE1LD_1RE0LG_1RF0RC_1RG0RA_0LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_10604_02 : ~halts (TM_from_str "1RB1RB_0LC---_0RE1LD_1RE0LG_1RF1RC_1RG0RA_0LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10604_03 : ~halts (TM_from_str "1RB1RB_0LC---_0RF0LD_0RE1LG_1LB1RC_0LG0RD_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10604_04 : ~halts (TM_from_str "1RB1RB_0LC---_0RG0LD_1RE1LG_0RF0LF_1RA1RC_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10604_05 : ~halts (TM_from_str "1RB1RB_0LC---_0RG0LD_1RE1LG_0RF1LF_1RA1RC_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10604_06 : ~halts (TM_from_str "1RB1RB_0LC---_1LD0LC_0RE0LG_1RF1RE_0RA0RD_0LC1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10604_07 : ~halts (TM_from_str "1RB1RB_0LC---_1LD0LC_0RE0LG_1RF1RE_0RA0RD_0LF1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10604_08 : ~halts (TM_from_str "1RB1RB_0LC---_1LD0LC_0RE0LG_1RF1RE_0RA0RD_1LF1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10604_09 : ~halts (TM_from_str "1RB1RB_0LC---_1LD0LC_0RE0LG_1RF1RE_0RA0RD_1RB1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_10604_10 : ~halts (TM_from_str "1RB1RB_0LC---_1LD0LC_0RE0LG_1RF1RE_0RA0RD_1RG1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10604_11 : ~halts (TM_from_str "1RB1RB_0LC---_1LD0LC_1RE0LA_0RF0RE_1RG0RE_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10604_12 : ~halts (TM_from_str "1RB1RB_0LC---_1LD0LC_1RE0RG_0RA0RF_1RD---_0RE1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10604_13 : ~halts (TM_from_str "1RB1RB_0LC---_1LD0LC_1RE1RG_0RA0RF_1RD0RE_1LE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=00 d1=01 d1a=1 *)
Lemma sbc7_10604_14 : ~halts (TM_from_str "1RB1RB_0LC---_1LD0LD_1RE1LC_1LF0RG_1RF1RG_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0] [0;1] [1;1] [1] [0] 15000%N. Qed.
