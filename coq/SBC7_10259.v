(* SBC7_10259.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10259) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10259_00 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD0RA_0RE0LD_1LF0LB_0LA---_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD0LA_0LE0RD_1RF0RB_0RA---_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10259_01 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD0RA_0RE0LD_1LF0LB_0LA---_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD0LA_0LE0RD_1RF0RB_0RA---_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10259_02 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD0RA_0RE0LD_1LF0LB_0LA---_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD0LA_0LE0RD_1RF0RB_0RA---_1LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10259_03 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD0RA_0RE0LD_1LF1RD_0LA---_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD0LA_0LE0RD_1RF1LD_0RA---_0RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10259_04 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD0RA_0RE0LD_1LF1RD_0LA---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD0LA_0LE0RD_1RF1LD_0RA---_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10259_05 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD0RA_0RE0LD_1LF1RD_0LA---_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD0LA_0LE0RD_1RF1LD_0RA---_0RB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10259_06 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD0RA_0RE0LD_1LF1RD_0LA---_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD0LA_0LE0RD_1RF1LD_0RA---_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10259_07 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD0RA_0RE0LD_1LF1RD_0LA---_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD0LA_0LE0RD_1RF1LD_0RA---_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10259_08 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD0RA_0RE0LD_1LF1RD_0LA---_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD0LA_0LE0RD_1RF1LD_0RA---_1LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_10259_09 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD0RB_1LE1RA_---0LF_0LA1LB_0LB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_10259_10 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD0RB_1LE1RA_---0LF_0LA1LE_0LB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10259_11 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD1RD_0RE---_1LF1RA_1LG0LG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10259_12 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD1RE_0LE1LA_0RG1RF_1LG---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10259_13 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD1RE_0LE1LD_0RG1RF_1LG---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10259_14 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD1RE_0RE1RF_1LC0RG_1LG---_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
