(* SBC7_10834.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10834) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10834_00 : ~halts (TM_from_str "1RB1RC_0LC---_1RF1LD_1LE1RE_0LC0LC_0RG0RF_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10834_01 : ~halts (TM_from_str "1RB1RC_0LC---_1RF1LD_1LE1RE_0LC0LC_0RG0RF_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10834_02 : ~halts (TM_from_str "1RB1RC_0LC---_1RF1LD_1LE1RE_0LC0LC_0RG0RF_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10834_03 : ~halts (TM_from_str "1RB1RC_0LC---_1RF1LD_1LE1RE_0LC0LC_1RG0RF_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10834_04 : ~halts (TM_from_str "1RB1RC_0LC---_1RF1LD_1LE1RE_0LC0LC_1RG0RF_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10834_05 : ~halts (TM_from_str "1RB1RC_0LC---_1RF1LD_1LE1RE_0LC0LD_0RG0RF_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10834_06 : ~halts (TM_from_str "1RB1RC_0LC---_1RF1LD_1LE1RE_0LC0LD_0RG0RF_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10834_07 : ~halts (TM_from_str "1RB1RC_0LC---_1RF1LD_1LE1RE_0LC0LD_0RG0RF_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10834_08 : ~halts (TM_from_str "1RB1RC_0LC---_1RF1LD_1LE1RE_0LC0LD_0RG0RF_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_10834_09 : ~halts (TM_from_str "1RB1RC_0LC---_1RG0RD_1RE0LG_1LF0RA_1LD1LF_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_1LG0LD_1LE0RG_1RF0LA_1RD1RF_0RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_10834_10 : ~halts (TM_from_str "1RB1RC_0LC---_1RG0RD_1RE0LG_1LF0RA_1LD1LF_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_1LG0LD_1LE0RG_1RF0LA_1RD1RF_0RF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_10834_11 : ~halts (TM_from_str "1RB1RC_0LC---_1RG1LD_1LE1RE_1RF0LC_0RD0RA_1RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=00 qR=00 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10834_12 : ~halts (TM_from_str "1RB1RC_0LC0LA_0RD0LC_1LE1RF_1LA0RG_0RE1LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [0;0] [0;0] [1;0] [0;0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_10834_13 : ~halts (TM_from_str "1RB1RC_0LC0LA_1RB0LD_1RE1LB_0RF---_1RG0RE_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110001 d1=110101 d1a=1101 *)
Lemma sbc7_10834_14 : ~halts (TM_from_str "1RB1RC_0LC0LA_1RB0LD_1RE1LB_0RF---_1RG0RE_1LG1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;0;1;0;1] [0;0;1;0;0;1] [1;1;0;1] [0;0;1] 15000%N. Qed.
