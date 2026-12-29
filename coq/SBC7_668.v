(* SBC7_668.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 668) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_668_00 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LD_0LE0LF_1RA1RG_1LD1LB_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RD_0RE0RF_1LA1LG_1RD1RB_0RG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_668_01 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LD_1RE0RG_1RF0LB_0LF1RA_0LB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_668_02 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LD_1RE0RG_1RF0LB_0RB1RA_0LB0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_668_03 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LD_1RE0RG_1RF0LB_1RB1RA_0LB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_668_04 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LD_1RE0RG_1RF0LB_1RB1RA_0LB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_668_05 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LD_1RE1RG_1RF0LB_0LF1RA_1LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_668_06 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LD_1RE1RG_1RF0LB_0RB1RA_1LB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_668_07 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LD_1RE1RG_1RF0LB_1RB1RA_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_668_08 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LD_1RE1RG_1RF0LB_1RB1RA_1LG0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_668_09 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1LB_1RB0LF_0RA1RF_0LB0LG_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RD1RB_1LB0RF_0LA1LF_0RB0RG_0LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_668_10 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1LB_1RB0LF_0RA1RF_0LB0LG_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RD1RB_1LB0RF_0LA1LF_0RB0RG_1LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_668_11 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1LB_1RB0LG_0LF0RF_0RA1RB_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RD1RB_1LB0RG_0RF0LF_0LA1LB_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_668_12 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1LB_1RB0LG_1RB0RF_0RA1RB_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RD1RB_1LB0RG_1LB0LF_0LA1LB_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011000 d1a=- *)
Lemma sbc7_668_13 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1LB_1RB0RF_0LG1RD_0RA1LE_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RD1RB_1LB0LF_0RG1LD_0LA1RE_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;0;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_668_14 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1LB_1RB1LE_1RG0RF_0RA1RB_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RD1RB_1LB1RE_1LG0LF_0LA1LB_1RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.
