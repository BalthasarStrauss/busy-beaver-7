(* SBC7_7765.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7765) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7765_00 : ~halts (TM_from_str "1RB1LC_1LC---_0LF0RD_0RE0LD_1LC1RG_1RD0LA_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_7765_01 : ~halts (TM_from_str "1RB1LC_1LC---_0RG1RD_0LE0LC_1RF1LD_0RG0RF_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_7765_02 : ~halts (TM_from_str "1RB1LC_1LC---_1LC0LD_1LE0LA_1LF0RG_1RE0LA_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC---_1RC0RD_1RE0RA_1RF0LG_1LE0RA_1LA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_7765_03 : ~halts (TM_from_str "1RB1LC_1LC---_1LD0RA_0RE0RC_1LF1RD_0LG0LF_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC---_1RD0LA_0LE0LC_1RF1LD_0RG0RF_0LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_7765_04 : ~halts (TM_from_str "1RB1LC_1LC---_1LD0RA_0RE0RC_1LF1RD_0LG0LF_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC---_1RD0LA_0LE0LC_1RF1LD_0RG0RF_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7765_05 : ~halts (TM_from_str "1RB1LC_1LC---_1LE0RD_0RG0LB_1RF0RD_0RC0RG_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_7765_06 : ~halts (TM_from_str "1RB1LC_1LC---_1LE0RD_0RG0LC_1RF0LA_1RC1RE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_7765_07 : ~halts (TM_from_str "1RB1LC_1LC---_1LE0RD_1LE0LB_1RF0LA_1RG0RF_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_7765_08 : ~halts (TM_from_str "1RB1LC_1LC---_1LE1RD_0LG0LA_1RF0LA_1RG0RF_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_7765_09 : ~halts (TM_from_str "1RB1LC_1LC---_1LE1RD_0RF0LA_1RF0LA_1RG0RF_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_7765_10 : ~halts (TM_from_str "1RB1LC_1LC---_1LF1RD_1RF0RE_1LF0RG_0LA0RF_1RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011001 d1=011011 d1a=- *)
Lemma sbc7_7765_11 : ~halts (TM_from_str "1RB1LC_1LC---_1LG0LD_1LE1LE_1RF0RG_1RA0RE_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC---_1RG0RD_1RE1RE_1LF0LG_1LA0LE_1LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;1;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7765_12 : ~halts (TM_from_str "1RB1LC_1LC---_1RA0LD_0LE1RB_1LF0RF_0RG0LB_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC---_1LA0RD_0RE1LB_1RF0LF_0LG0RB_1LE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7765_13 : ~halts (TM_from_str "1RB1LC_1LC---_1RA0LD_1RE0LA_0RF1LG_1RC1RD_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7765_14 : ~halts (TM_from_str "1RB1LC_1LC---_1RA0LD_1RE0LA_0RF1LG_1RC1RD_0RG0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
