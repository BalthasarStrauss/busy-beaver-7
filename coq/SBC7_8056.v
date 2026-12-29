(* SBC7_8056.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8056) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_8056_00 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1LA_1LE1RB_0LF---_0LA0LG_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1RA_1RE1LB_0RF---_0RA0RG_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8056_01 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1LC_1LE0LG_0LF---_0LA0LE_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1RC_1RE0RG_0RF---_0RA0RE_0LA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8056_02 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1LC_1LE0RG_0LF---_0LA0LE_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1RC_1RE0LG_0RF---_0RA0RE_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_8056_03 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1LC_1LE0RG_0LF---_1LA0LE_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1RC_1RE0LG_0RF---_1RA0RE_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_8056_04 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1LC_1LE0RG_0LF---_1LA0LE_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1RC_1RE0LG_0RF---_1RA0RE_1RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=110101 d1a=1101 *)
Lemma sbc7_8056_05 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1LC_1LE0RG_0LF---_1LA0LE_1LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1RC_1RE0LG_0RF---_1RA0RE_1RG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;0;1;0;1] [0;0;1;0;0;1] [1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_8056_06 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1LC_1LE1LA_0LF---_0LA0LE_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1RC_1RE1RA_0RF---_0RA0RE_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8056_07 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1LC_1LE1RB_0LF---_0LA0LE_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1RC_1RE1LB_0RF---_0RA0RE_0LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8056_08 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1LC_1LE1RB_0LF---_0LA0LE_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1RC_1RE1LB_0RF---_0RA0RE_1RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8056_09 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1LC_1LE1RB_0LF---_0LA0LE_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1RC_1RE1LB_0RF---_0RA0RE_1RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_8056_10 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1LC_1LE1RB_0LF---_0LA0LG_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1RC_1RE1LB_0RF---_0RA0RG_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8056_11 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1LC_1LE1RB_0LF0LB_0LA0LE_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1RC_1RE1LB_0RF0RB_0RA0RE_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8056_12 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1LC_1LE1RG_0LF---_0LA0LE_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1RC_1RE1LG_0RF---_0RA0RE_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8056_13 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1LG_1LE1LB_0LF---_0LA0LE_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1RG_1RE1RB_0RF---_0RA0RE_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_8056_14 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1LG_1LE1LG_0LF---_0LA0LE_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1RG_1RE1RG_0RF---_0RA0RE_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.
