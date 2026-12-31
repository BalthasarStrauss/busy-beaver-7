(* SBC7_12140.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12140) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=111110 d1=111111 d1a=1 *)
Lemma sbc7_12140_00 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1LF_1RB0LE_1LG1LF_1LC0LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1RF_1LB0RE_1RG1RF_1RC0RB_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111110 d1=111111 d1a=1 *)
Lemma sbc7_12140_01 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1LF_1RB0LE_1LG1LF_1LC0LB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1RF_1LB0RE_1RG1RF_1RC0RB_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_12140_02 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1LF_1RG0LE_1LF1LF_1LC0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1RF_1LG0RE_1RF1RF_1RC0RG_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12140_03 : ~halts (TM_from_str "1RB1RF_1RC0RA_1RD0LE_1LC---_1RA1LE_0RC0RG_0LD1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A F (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12140_04 : ~halts (TM_from_str "1RB1RF_1RC0RA_1RD0LE_1LC---_1RA1LE_0RG0RG_0LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A F (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12140_05 : ~halts (TM_from_str "1RB1RF_1RC0RA_1RD0LE_1LC---_1RA1LE_1LA0RG_0LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A F (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12140_06 : ~halts (TM_from_str "1RB1RF_1RC0RA_1RD0LE_1LC---_1RA1LE_1LE0RG_0LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A F (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_12140_07 : ~halts (TM_from_str "1RB1RF_1RC0RA_1RD0LE_1LC---_1RA1LE_1RE0RG_0LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A F (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12140_08 : ~halts (TM_from_str "1RB1RF_1RC0RA_1RD1RF_1LE---_0LA1LE_0RG0RB_0LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12140_09 : ~halts (TM_from_str "1RB1RF_1RC0RA_1RD1RF_1LE---_0LA1LE_0RG0RB_0LD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12140_10 : ~halts (TM_from_str "1RB1RF_1RC0RA_1RD1RF_1LE---_0LA1LE_0RG0RB_1LE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12140_11 : ~halts (TM_from_str "1RB1RF_1RC0RA_1RD1RF_1LE---_0LA1LE_0RG0RB_1LE0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12140_12 : ~halts (TM_from_str "1RB1RF_1RC0RA_1RD1RF_1LE---_0LA1LE_0RG0RB_1LF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12140_13 : ~halts (TM_from_str "1RB1RF_1RC0RA_1RD1RF_1LE---_0LA1LE_0RG0RB_1RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12140_14 : ~halts (TM_from_str "1RB1RF_1RC0RA_1RD1RF_1LE---_0LA1LE_0RG0RB_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
