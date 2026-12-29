(* SBC7_1688.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1688) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1688_00 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD0LD_0RG0RE_1RD1LF_0LA---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1688_01 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD0RG_0RC1LE_1RA0RD_1LB0LF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1688_02 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD0RG_1RE1LD_0RC1RF_1LA0RE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_1688_03 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD1RE_0LG0LA_0RF1RB_0RC0RF_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_1688_04 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD1RE_1LG0LA_0RF0RD_0RC0RF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_1688_05 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD1RE_1LG0LA_0RF1RB_0RC0RF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1688_06 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD1RG_1RE1LD_0RC1RF_1LA0RE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1688_07 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD1RG_1RE1LD_0RC1RF_1LA0RE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1688_08 : ~halts (TM_from_str "1RB0LB_1RC0LG_0LD1LF_1RF1LE_1LG0RC_0RE---_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RG_0RD1RF_1LF1RE_1RG0LC_0LE---_0RD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_1688_09 : ~halts (TM_from_str "1RB0LB_1RC0LG_0LD1RF_0LA0RE_1LD---_0RG0RD_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_1688_10 : ~halts (TM_from_str "1RB0LB_1RC0LG_0LD1RF_0LA0RE_1LD---_0RG1RD_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1688_11 : ~halts (TM_from_str "1RB0LB_1RC0LG_0RD1LA_1LE1RC_0LF0LF_0RA1LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RG_0LD1RA_1RE1LC_0RF0RF_0LA1RD_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_1688_12 : ~halts (TM_from_str "1RB0LB_1RC0LG_1LD0LB_1RE0LC_0RF0RE_1RA0RC_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1688_13 : ~halts (TM_from_str "1RB0LB_1RC0LG_1LD0LE_0RF0LA_1RD0RE_1RA0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1688_14 : ~halts (TM_from_str "1RB0LB_1RC0LG_1LD0LE_1RE0LA_0RF0RD_1RA0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
