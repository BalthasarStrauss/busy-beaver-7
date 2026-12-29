(* SBC7_247.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 247) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_247_00 : ~halts (TM_from_str "1RB---_0LC1LD_1RA1LD_0LE0RF_1LF0RA_0LC1RG_0RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_247_01 : ~halts (TM_from_str "1RB---_0LC1LD_1RD0LB_0LE0LG_0RF1RA_1LC0RE_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_1LD0RB_0RE0RG_0LF1LA_1RC0LE_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_247_02 : ~halts (TM_from_str "1RB---_0LC1LD_1RE1RD_0LB0RE_0RF0LA_0RG0RE_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_247_03 : ~halts (TM_from_str "1RB---_0LC1LE_0LD0LB_1LE1LF_0RF0RB_1LB1RG_0RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_0RD0RB_1RE1RF_0LF0LB_1RB1LG_0LE1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_247_04 : ~halts (TM_from_str "1RB---_0LC1LE_0LD0LB_1LE1LF_0RF0RF_1LB1RG_0RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_0RD0RB_1RE1RF_0LF0LF_1RB1LG_0LE1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_247_05 : ~halts (TM_from_str "1RB---_0LC1LE_0LD0LB_1LE1LG_1LF0RG_0RE1RA_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_0RD0RB_1RE1RG_1RF0LG_0LE1LA_1RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_247_06 : ~halts (TM_from_str "1RB---_0LC1LE_0LD0LB_1RA1LF_0RF0RF_1LB1RG_0RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_0RD0RB_1LA1RF_0LF0LF_1RB1LG_0LE1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_247_07 : ~halts (TM_from_str "1RB---_0LC1LE_0LD1LB_0RE0LA_1RF0RE_0RG1RB_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_0RD1RB_0LE0RA_1LF0LE_0LG1LB_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_247_08 : ~halts (TM_from_str "1RB---_0LC1LE_0LD1LB_1RE1RB_0RF0LA_0RG0RE_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_247_09 : ~halts (TM_from_str "1RB---_0LC1LE_0LD1RC_1RE1LB_0RF0LA_0RG0RE_1LB1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_247_10 : ~halts (TM_from_str "1RB---_0LC1LE_0RD0LB_1LE1RG_0LF0RC_1RC1LE_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_247_11 : ~halts (TM_from_str "1RB---_0LC1LE_1LD0RD_1RE1LA_0RF0LG_0RG0LB_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_1RD0LD_1LE1RA_0LF0RG_0LG0RB_1RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_247_12 : ~halts (TM_from_str "1RB---_0LC1LE_1LE0LD_1RE1LF_0RF0RB_1LG1RE_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_1RE0RD_1LE1RF_0LF0LB_1RG1LE_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_247_13 : ~halts (TM_from_str "1RB---_0LC1LE_1RD1LB_1LE1RF_0LG1LC_1LC0RG_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_1LD1RB_1RE1LF_0RG1RC_1RC0LG_1LA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_247_14 : ~halts (TM_from_str "1RB---_0LC1LE_1RE1LD_0LE1LG_0RF0LB_1LB0RB_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_1LE1RD_0RE1RG_0LF0RB_1RB0LB_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
