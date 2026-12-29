(* SBC7_002.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_002_00 : ~halts (TM_from_str "1RB---_0LC0RD_1RE1LD_0LB1LE_0RF1LA_0RG0RE_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_002_01 : ~halts (TM_from_str "1RB---_0LC0RE_0RD1LD_1RB0LE_1LF1RG_1LD0LA_0LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_0LD1RD_1LB0RE_1RF1LG_1RD0RA_0RG0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_002_02 : ~halts (TM_from_str "1RB---_0LC0RE_1RE1LD_0LC0RE_0RF0LF_1LD1RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_002_03 : ~halts (TM_from_str "1RB---_0LC0RE_1RE1LD_0LC1LG_0RF0LA_1LB1RG_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_002_04 : ~halts (TM_from_str "1RB---_0LC0RE_1RE1LD_0LC1LG_0RF0LA_1LD1RG_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_002_05 : ~halts (TM_from_str "1RB---_0LC0RE_1RE1RD_1LB1RF_0RD0LD_0RB1RG_0LG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_002_06 : ~halts (TM_from_str "1RB---_0LC0RF_0RE1RD_1LE0LB_1RB0LD_1RG1RA_0LG1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_002_07 : ~halts (TM_from_str "1RB---_0LC0RF_1LG0LD_1LE0RA_1RB1LB_1RC1LF_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1RG0RD_1RE0LA_1LB1RB_1LC1RF_1RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_002_08 : ~halts (TM_from_str "1RB---_0LC0RG_0LE1RD_1LE0LC_0RG0LF_1LD1LA_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_0RE1LD_1RE0RC_0LG0RF_1RD1RA_1LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_002_09 : ~halts (TM_from_str "1RB---_0LC1LC_0RF1RD_1LE0RF_1RG1LC_0RG0LF_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_002_10 : ~halts (TM_from_str "1RB---_0LC1LC_1RF0LD_0RE0LF_0LC0RF_0RG1RA_1LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_002_11 : ~halts (TM_from_str "1RB---_0LC1LD_0RF0LD_0LE1LC_1RC1LG_1LD0RD_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_0LF0RD_0RE1RC_1LC1RG_1RD0LD_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_002_12 : ~halts (TM_from_str "1RB---_0LC1LD_0RF0RD_1LE1RC_1LB1LF_1LG1LA_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_0LF0LD_1RE1LC_1RB1RF_1RG1RA_0LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_002_13 : ~halts (TM_from_str "1RB---_0LC1LE_0LD0LB_1LE1LF_0RF0LG_1LB1RG_0RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_0RD0RB_1RE1RF_0LF0RG_1RB1LG_0LE1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_002_14 : ~halts (TM_from_str "1RB---_0LC1LE_0LF1LD_1LA0LC_1RF1RE_1LD0RG_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.
