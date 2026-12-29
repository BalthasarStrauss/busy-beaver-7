(* SBC7_278.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 278) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_278_00 : ~halts (TM_from_str "1RB---_0LC1LC_1LE1RD_0RC0LE_0LF0RA_1RD1LG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RC_1RE1LD_0LC0RE_0RF0LA_1LD1RG_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_278_01 : ~halts (TM_from_str "1RB---_0LC1LD_0RF0RD_1LE1RC_1LB1LF_1LG1LA_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_0LF0LD_1RE1LC_1RB1RF_1RG1RA_1LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_278_02 : ~halts (TM_from_str "1RB---_0LC1LD_1RD1LB_0RE0LA_1LG1RF_1RG0RG_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_278_03 : ~halts (TM_from_str "1RB---_0LC1LD_1RE1LD_0LB0RE_0RF0LA_0RG0RE_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_278_04 : ~halts (TM_from_str "1RB---_0LC1LD_1RE1RD_0LB1LE_0RF0LA_0RG0RE_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_278_05 : ~halts (TM_from_str "1RB---_0LC1LE_0LC0RD_1RE1LF_0RF0RB_1LG0LA_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_0RC0LD_1LE1RF_0LF0LB_1RG0RA_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_278_06 : ~halts (TM_from_str "1RB---_0LC1LE_0LD0LB_1RA1LF_0RF0LG_1LB1RG_0RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_0RD0RB_1LA1RF_0LF0RG_1RB1LG_0LE1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_278_07 : ~halts (TM_from_str "1RB---_0LC1LE_0LD0LB_1RA1LG_1LF0RG_0RE1RA_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_0RD0RB_1LA1RG_1RF0LG_0LE1LA_1RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_278_08 : ~halts (TM_from_str "1RB---_0LC1LE_1RE1LD_0LE0LG_0RF0LB_1LB0RB_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_1LE1RD_0RE0RG_0LF0RB_1RB0LB_0LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_278_09 : ~halts (TM_from_str "1RB---_0LC1LE_1RE1LD_0LE1LG_0RF0LG_1LG0RB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_1LE1RD_0RE1RG_0LF0RG_1RG0LB_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111110 d1=110110 d1a=- *)
Lemma sbc7_278_10 : ~halts (TM_from_str "1RB---_0LC1LE_1RF0LD_1RE0RC_1LB0LB_0RG1RB_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_1LF0RD_1LE0LC_1RB0RB_0LG1LB_0LA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_278_11 : ~halts (TM_from_str "1RB---_0LC1LE_1RF1LD_1LE1RF_0LB0RE_0RG0RA_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RE_1LF1RD_1RE1LF_0RB0LE_0LG0LA_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_278_12 : ~halts (TM_from_str "1RB---_0LC1LF_0LD0LB_1RE1LG_0RF1RA_0RG0RB_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_0RD0RB_1LE1RG_0LF1LA_0LG0LB_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_278_13 : ~halts (TM_from_str "1RB---_0LC1LF_0RF0LD_0LE0RE_1RC1LG_1LD1LE_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_0LF0RD_0RE0LE_1LC1RG_1RD1RE_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_278_14 : ~halts (TM_from_str "1RB---_0LC1LF_0RG0LD_0LE1RC_0RF1LB_1LA1RC_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_0LG0RD_0RE1LC_0LF1RB_1RA1LC_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
