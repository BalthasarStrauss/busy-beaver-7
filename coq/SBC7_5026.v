(* SBC7_5026.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5026) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5026_00 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RD0LD_1LE---_0LF1LE_1RF1RG_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5026_01 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RE0LD_0LB0LF_1RA0RF_0RE1RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5026_02 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RE0LD_1LC0LF_1RA0RE_0RE1RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5026_03 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RE0LD_1LC0LF_1RA0RE_0RE1RD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_5026_04 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RF0LD_1LE0LB_0RD0RF_1RA0RC_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5026_05 : ~halts (TM_from_str "1RB0RB_1RC---_0LD0LD_1RE1LC_1LF1RG_1RE1LF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5026_06 : ~halts (TM_from_str "1RB0RB_1RC---_0RD0LA_1LE0LG_0LF0LF_1LB1LD_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC---_0LD0RA_1RE0RG_0RF0RF_1RB1RD_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5026_07 : ~halts (TM_from_str "1RB0RB_1RC---_0RD0LA_1LE1LB_0LF1RG_1RC1LD_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC---_0LD0RA_1RE1RB_0RF1LG_1LC1RD_0RF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_5026_08 : ~halts (TM_from_str "1RB0RB_1RC---_0RD0RD_1RE0LF_1RF0LG_1LD1LG_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_5026_09 : ~halts (TM_from_str "1RB0RB_1RC---_0RD0RD_1RE0LF_1RF1RB_1LD1LG_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_5026_10 : ~halts (TM_from_str "1RB0RB_1RC---_0RD1LE_1LE1RF_0LF1RA_1RG0LC_0RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_5026_11 : ~halts (TM_from_str "1RB0RB_1RC---_0RD1LE_1LE1RG_0LF0RA_0LA0LG_0RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_5026_12 : ~halts (TM_from_str "1RB0RB_1RC---_0RD1LE_1LE1RG_0LF0RA_0LG0RE_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5026_13 : ~halts (TM_from_str "1RB0RB_1RC---_0RD1RA_0LE0RF_1RF0LF_0RG0LF_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5026_14 : ~halts (TM_from_str "1RB0RB_1RC---_0RD1RA_0LE0RF_1RF0LF_0RG1RD_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
