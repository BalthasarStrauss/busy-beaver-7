(* SBC7_203.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 203) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_203_00 : ~halts (TM_from_str "1RB---_0LC0RF_0LF0RD_0RE0LB_1LC1RD_1LG1LE_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0RF0LD_0LE0RB_1RC1LD_1RG1RE_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_203_01 : ~halts (TM_from_str "1RB---_0LC0RF_0LF0RD_0RE0LB_1LC1RD_1LG1LE_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0RF0LD_0LE0RB_1RC1LD_1RG1RE_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_203_02 : ~halts (TM_from_str "1RB---_0LC0RF_0LF0RD_0RE0LB_1LC1RD_1LG1LE_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0RF0LD_0LE0RB_1RC1LD_1RG1RE_0RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_203_03 : ~halts (TM_from_str "1RB---_0LC0RF_0LF0RD_0RE0LB_1LC1RD_1LG1LE_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0RF0LD_0LE0RB_1RC1LD_1RG1RE_0RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_203_04 : ~halts (TM_from_str "1RB---_0LC0RF_0LF0RD_0RE0LB_1LC1RD_1LG1LE_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0RF0LD_0LE0RB_1RC1LD_1RG1RE_0RA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_203_05 : ~halts (TM_from_str "1RB---_0LC0RF_0LF0RD_0RE0LB_1LC1RD_1LG1LE_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0RF0LD_0LE0RB_1RC1LD_1RG1RE_0RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_203_06 : ~halts (TM_from_str "1RB---_0LC0RF_0RA1RD_1LE0LB_1RB0LD_1RG1RA_0LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_203_07 : ~halts (TM_from_str "1RB---_0LC0RF_0RA1RD_1LE0LB_1RB0LD_1RG1RA_1RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_203_08 : ~halts (TM_from_str "1RB---_0LC0RF_0RD1LD_1LE1LA_1LC0LB_0LA1RG_0RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0LD1RD_1RE1RA_1RC0RB_0RA1LG_0LD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_203_09 : ~halts (TM_from_str "1RB---_0LC0RF_0RE1RD_1LE0LB_1RB0LD_1RG1RA_0LF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_203_10 : ~halts (TM_from_str "1RB---_0LC0RF_0RE1RD_1LE0LB_1RB0LD_1RG1RA_1RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_203_11 : ~halts (TM_from_str "1RB---_0LC0RF_0RF1RD_1LE0RE_1RG1LC_0RG0LF_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_203_12 : ~halts (TM_from_str "1RB---_0LC0RF_0RG0LD_1LE1LA_0RD0LB_1LC0RF_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0LG0RD_1RE1RA_0LD0RB_1RC0LF_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_203_13 : ~halts (TM_from_str "1RB---_0LC0RF_0RG1LD_0LE1LG_0RF0LB_1LB0RG_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0LG1RD_0RE1RG_0LF0RB_1RB0LG_1RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_203_14 : ~halts (TM_from_str "1RB---_0LC0RF_0RG1LD_0LE1LG_0RF0LB_1LB0RG_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0LG1RD_0RE1RG_0LF0RB_1RB0LG_1RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
