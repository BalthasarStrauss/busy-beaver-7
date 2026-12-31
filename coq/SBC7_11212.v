(* SBC7_11212.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11212) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11212_00 : ~halts (TM_from_str "1RB1RD_0LC---_1LG0LD_1RE1LG_1RF1RC_1RA0RE_1LF0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_11212_01 : ~halts (TM_from_str "1RB1RD_0LC---_1LG0LD_1RE1LG_1RF1RC_1RA0RE_1RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_11212_02 : ~halts (TM_from_str "1RB1RD_0LC---_1RA1LC_1LE0RE_1RC1LF_1RG0LF_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 1%nat C A D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_11212_03 : ~halts (TM_from_str "1RB1RD_0LC---_1RA1LC_1RE0LF_0RC0RG_1RG1LF_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_11212_04 : ~halts (TM_from_str "1RB1RD_0LC---_1RA1LD_0RE0LF_1RG0LB_1RE0LC_1RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_11212_05 : ~halts (TM_from_str "1RB1RD_0LC---_1RA1LD_0RE1LF_1RG0LB_1RG0RC_1RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_11212_06 : ~halts (TM_from_str "1RB1RD_0LC---_1RA1LD_0RE1LF_1RG0LB_1RG0RE_1RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11212_07 : ~halts (TM_from_str "1RB1RD_0LC---_1RC1RD_0RE0RG_1LF0LE_0LC1LF_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11212_08 : ~halts (TM_from_str "1RB1RD_0LC---_1RC1RD_1RE0RG_0LF0LF_0LC1LF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11212_09 : ~halts (TM_from_str "1RB1RD_0LC---_1RC1RD_1RE0RG_0LF0LF_0LC1LF_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11212_10 : ~halts (TM_from_str "1RB1RD_0LC---_1RD0LD_0RE1RB_1LB1RF_0RG1LA_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11212_11 : ~halts (TM_from_str "1RB1RD_0LC---_1RD0LD_0RE1RB_1LF1RG_0LC0RD_0RF1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_11212_12 : ~halts (TM_from_str "1RB1RD_0LC---_1RD1LD_0RE0LD_1LB1RF_1LC1RG_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_11212_13 : ~halts (TM_from_str "1RB1RD_0LC---_1RD1LD_0RE0LD_1LB1RF_1RG0LC_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_11212_14 : ~halts (TM_from_str "1RB1RD_0LC---_1RD1LD_0RE0LD_1LB1RF_1RG1RG_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.
