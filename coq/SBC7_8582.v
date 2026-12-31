(* SBC7_8582.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8582) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8582_00 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RF_0LE1LF_0RG1LF_0LA1RB_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LF_0RE1RF_0LG1RF_0RA1LB_1LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8582_01 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RF_0LE1RA_0RG1LF_0LA1RB_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LF_0RE1LA_0LG1RF_0RA1LB_1LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_8582_02 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RF_0RA0LE_0LA0LC_1RG0LC_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_8582_03 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RF_0RA0LF_0LA0LC_1RG0LC_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8582_04 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RF_0RA0LG_1RC0RB_1RE0LC_1LD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8582_05 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RF_0RA0LG_1RC0RB_1RE0LC_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8582_06 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RF_0RA0LG_1RC0RB_1RE0LG_1LD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8582_07 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RF_0RA0LG_1RC0RB_1RE0LG_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8582_08 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RF_0RE---_0LG1LF_0LA0RB_1LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LF_0LE---_0RG1RF_0RA0LB_1RC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8582_09 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RF_0RE---_0LG1LF_0LA0RD_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LF_0LE---_0RG1RF_0RA0LD_0LC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8582_10 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RF_0RE---_0LG1LF_0LA1RB_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LF_0LE---_0RG1RF_0RA1LB_0LC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8582_11 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RF_0RE0LA_0LG1LF_0LA1RB_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LF_0LE0RA_0RG1RF_0RA1LB_1LC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8582_12 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RF_0RE0LG_1LF0LD_0LA0RD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LF_0LE0RG_1RF0RD_0RA0LD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8582_13 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RF_0RE0RE_0LG1LF_0LA1RB_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LF_0LE0LE_0RG1RF_0RA1LB_1LC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8582_14 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RF_0RE0RG_1LD1LF_0LA1RB_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC---_1RD0LF_0LE0LG_1RD1RF_0RA1LB_0RF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
