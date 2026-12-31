(* SBC7_8447.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8447) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_8447_00 : ~halts (TM_from_str "1RB1LE_0LC0LE_1RD1LB_0RA0RE_0RF1RB_0RG1RC_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_8447_01 : ~halts (TM_from_str "1RB1LE_0LC0LE_1RD1LB_0RA0RE_0RF1RB_1RG1RC_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_8447_02 : ~halts (TM_from_str "1RB1LE_0LC0LE_1RD1LB_0RA0RE_0RF1RB_1RG1RC_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_8447_03 : ~halts (TM_from_str "1RB1LE_0LC0LE_1RF0RD_1LA---_0RA1LB_0RG0RF_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8447_04 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE---_1LF0RC_0LA1RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE---_1RF0LC_0RA1LG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8447_05 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE0LB_1LC0RC_0LG---_0RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE0RB_1RC0LC_0RG---_0LC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8447_06 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE0LB_1LC0RC_0LG---_0RC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE0RB_1RC0LC_0RG---_0LC1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8447_07 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE0LB_1LC0RC_0LG---_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE0RB_1RC0LC_0RG---_1RE1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8447_08 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE0LB_1LC0RC_0LG---_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE0RB_1RC0LC_0RG---_1LB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8447_09 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE0LB_1LC0RC_0LG---_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE0RB_1RC0LC_0RG---_1LC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8447_10 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE0LB_1LC0RC_0LG---_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE0RB_1RC0LC_0RG---_1LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8447_11 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE0LB_1LC0RC_0LG---_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE0RB_1RC0LC_0RG---_1LD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8447_12 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE0LB_1LC0RC_0RG---_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE0RB_1RC0LC_0LG---_1RF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_8447_13 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE0LB_1LC0RC_0RG---_1LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE0RB_1RC0LC_0LG---_1RG0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8447_14 : ~halts (TM_from_str "1RB1LE_0LC0LF_0LA1RD_0RE0LB_1LC0RC_1RG---_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0RF_0RA1LD_0LE0RB_1RC0LC_1LG---_0RG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
