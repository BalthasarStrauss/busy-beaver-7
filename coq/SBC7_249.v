(* SBC7_249.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 249) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_249_00 : ~halts (TM_from_str "1RB---_0LC1LF_1RA1RD_1RE1RD_1LF1RG_1LD0LB_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_249_01 : ~halts (TM_from_str "1RB---_0LC1LF_1RA1RD_1RE1RD_1LF1RG_1RD0LB_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_249_02 : ~halts (TM_from_str "1RB---_0LC1LF_1RF0LD_1LE1LA_1LC0LB_1LC0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_1LF0RD_1RE1RA_1RC0RB_1RC0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_249_03 : ~halts (TM_from_str "1RB---_0LC1LF_1RF1RD_1RE1RB_1LF1RG_1RD0LB_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_249_04 : ~halts (TM_from_str "1RB---_0LC1LF_1RG1LD_1LE0LC_1LA0RF_1LC1RE_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_1LG1RD_1RE0RC_1RA0LF_1RC1LE_1RC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_249_05 : ~halts (TM_from_str "1RB---_0LC1LG_0RF0LD_0LE1LA_1RC1LB_1LD0RD_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_0LF0RD_0RE1RA_1LC1RB_1RD0LD_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_249_06 : ~halts (TM_from_str "1RB---_0LC1LG_0RF0LD_0LE1LC_1RC1LB_1LD0RD_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_0LF0RD_0RE1RC_1LC1RB_1RD0LD_1RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_249_07 : ~halts (TM_from_str "1RB---_0LC1LG_0RF0LD_0LE1RC_1RF1LB_1LD0RD_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_0LF0RD_0RE1LC_1LF1RB_1RD0LD_1RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_249_08 : ~halts (TM_from_str "1RB---_0LC1LG_1LD0RD_1RE0LA_1RF0RD_1LB1RF_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_1RD0LD_1LE0RA_1LF0LD_1RB1LF_1RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_249_09 : ~halts (TM_from_str "1RB---_0LC1LG_1LF0RD_0RE0LC_1RC1RE_0LA0LB_1LD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_249_10 : ~halts (TM_from_str "1RB---_0LC1LG_1LF0RD_0RE0LC_1RC1RE_0LA0LB_1RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_249_11 : ~halts (TM_from_str "1RB---_0LC1LG_1RC1RD_0RE0LC_0RF0RC_1LG1RG_1LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_249_12 : ~halts (TM_from_str "1RB---_0LC1LG_1RC1RD_0RE0RE_0RF0RC_1LG1RG_1LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_249_13 : ~halts (TM_from_str "1RB---_0LC1LG_1RE1LD_0LB0RE_0RF0LA_0RG0RE_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_249_14 : ~halts (TM_from_str "1RB---_0LC1LG_1RE1LD_0LB1LE_0RF0LA_0RG0RE_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
