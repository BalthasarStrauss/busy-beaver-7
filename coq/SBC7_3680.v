(* SBC7_3680.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3680) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3680_00 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0LB_0RG0LA_1RC1LG_1RD---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3680_01 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0LF_1LE1LD_1RB0LC_0RG0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0RF_1RE1RD_1LB0RC_0LG0LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3680_02 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0LF_1LE1LD_1RB0LC_0RG0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0RF_1RE1RD_1LB0RC_0LG0LA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3680_03 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0LF_1LE1LD_1RB0LF_0RG0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0RF_1RE1RD_1LB0RF_0LG0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3680_04 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0LF_1LE1LD_1RB0LF_1RG0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0RF_1RE1RD_1LB0RF_1LG0LA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3680_05 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0LF_1LE1LD_1RB0LG_---0RA_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0RF_1RE1RD_1LB0RG_---0LA_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3680_06 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0LF_1LE1LD_1RB0LG_---0RA_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0RF_1RE1RD_1LB0RG_---0LA_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3680_07 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0LF_1RE0LA_1RC0LB_0RB0RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3680_08 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0LG_1LE1LD_1RB0LG_---0RA_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0RG_1RE1RD_1LB0RG_---0LA_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3680_09 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0LG_1LE1LD_1RB0LG_---0RA_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0RG_1RE1RD_1LB0RG_---0LA_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_3680_10 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_---1LA_1LF0LC_1RG1LA_1RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A G B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_3680_11 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_0RF0LA_1LD1RG_1RC1RE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3680_12 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_0RF0LE_1LD1RC_0RG1LB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3680_13 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_0RF0LE_1LD1RE_0RG1LB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3680_14 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_0RG0LA_1LA1RD_0LA---_1RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
