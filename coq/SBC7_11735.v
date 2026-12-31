(* SBC7_11735.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11735) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11735_00 : ~halts (TM_from_str "1RB1RE_1LC0RC_0LA1RD_0RB0LC_0LF---_1RB1LG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LC_0RA1LD_0LB0RC_0RF---_1LB1RG_0RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11735_01 : ~halts (TM_from_str "1RB1RE_1LC0RC_0LA1RD_0RB0LC_0LF---_1RD1LG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LC_0RA1LD_0LB0RC_0RF---_1LD1RG_0RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11735_02 : ~halts (TM_from_str "1RB1RE_1LC0RC_0LA1RD_0RF0RB_0LF0LE_1LB1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LC_0RA1LD_0LF0LB_0RF0RE_1RB1RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11735_03 : ~halts (TM_from_str "1RB1RE_1LC0RC_0LD1RB_0LE1LC_1RF1LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11735_04 : ~halts (TM_from_str "1RB1RE_1LC0RC_0LD1RB_0LE1LC_1RF1RC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11735_05 : ~halts (TM_from_str "1RB1RE_1LC0RC_0LD1RB_0LE1RD_1RF1LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11735_06 : ~halts (TM_from_str "1RB1RE_1LC0RC_0LD1RD_0LE0LC_1RF1LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11735_07 : ~halts (TM_from_str "1RB1RE_1LC0RC_0LD1RD_0LE0LE_1RF1LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_11735_08 : ~halts (TM_from_str "1RB1RE_1LC0RC_0LD1RD_1RC0LE_1RF1LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11735_09 : ~halts (TM_from_str "1RB1RE_1LC0RC_0LF1LD_0RA---_0RB0LC_1RE1LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LC_0RF1RD_0LA---_0LB0RC_1LE1RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11735_10 : ~halts (TM_from_str "1RB1RE_1LC0RC_0LF1LD_0RA---_0RB0LC_1RE1LG_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LC_0RF1RD_0LA---_0LB0RC_1LE1RG_0RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11735_11 : ~halts (TM_from_str "1RB1RE_1LC0RC_0LF1LD_0RA---_0RB0LC_1RE1LG_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LC_0RF1RD_0LA---_0LB0RC_1LE1RG_0RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11735_12 : ~halts (TM_from_str "1RB1RE_1LC0RC_0LG1LD_0RA---_0RB0LF_0LA0LC_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LC_0RG1RD_0LA---_0LB0RF_0RA0RC_1LF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11735_13 : ~halts (TM_from_str "1RB1RE_1LC0RC_0LG1RD_0LA0LE_0RB0LF_0LG---_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LC_0RG1LD_0RA0RE_0LB0RF_0RG---_1LD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11735_14 : ~halts (TM_from_str "1RB1RE_1LC0RC_0LG1RD_0RB1LA_0LG0LF_---0LE_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LC_0RG1LD_0LB1RA_0RG0RF_---0RE_1LD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
