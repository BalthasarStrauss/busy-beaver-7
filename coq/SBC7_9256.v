(* SBC7_9256.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9256) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_9256_00 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RE_0LA0LC_1LC0LF_0RA---_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LE_0RA0RC_1RC0RF_0LA---_0RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_9256_01 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RE_0LA0LC_1LC0LF_0RA---_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LE_0RA0RC_1RC0RF_0LA---_0RE1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_9256_02 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RE_0LA0LC_1LC0LF_0RA---_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LE_0RA0RC_1RC0RF_0LA---_1RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_9256_03 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RE_0LA0LC_1LC0LF_0RA---_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LE_0RA0RC_1RC0RF_0LA---_1RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_9256_04 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RE_0LA0LC_1LC0LF_0RA---_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LE_0RA0RC_1RC0RF_0LA---_1RF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_9256_05 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RE_0LA0LC_1LC0LF_0RA---_1LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LE_0RA0RC_1RC0RF_0LA---_1RG0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9256_06 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RF_0LA0LD_0LA1RD_1LA---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9256_07 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RF_0LA0LE_0RF1RD_1RA0LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9256_08 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RF_0LE1LB_1LF0RD_0LA1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LF_0RE1RB_1RF0LD_0RA1LB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9256_09 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RF_0LE1RB_1LF0RD_0LA1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LF_0RE1LB_1RF0LD_0RA1LB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9256_10 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RG_0LA---_0LF0RB_0RC0LD_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LG_0RA---_0RF0LB_0LC0RD_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9256_11 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RG_0LA---_0LF0RB_0RC0LD_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LG_0RA---_0RF0LB_0LC0RD_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9256_12 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RG_0LA---_0LF0RB_0RC0LD_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LG_0RA---_0RF0LB_0LC0RD_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9256_13 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RG_0LA---_0LF1RG_0RC0LD_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LG_0RA---_0RF1LG_0LC0RD_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_9256_14 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RG_0RE1LB_1LF1RD_0LA0LF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LG_0LE1RB_1RF1LD_0RA0RF_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
