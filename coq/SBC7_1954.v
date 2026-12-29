(* SBC7_1954.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1954) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1954_00 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD0LF_1LE0RB_0RF0LA_0RG0LF_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1954_01 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD0LF_1LE0RB_0RF0LA_0RG1LB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1954_02 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD0LF_1LE0RB_0RF0LA_0RG1RC_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1954_03 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD0LF_1LE0RB_0RF0LA_0RG1RC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1954_04 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD0LF_1LE0RB_0RG0LA_0RD0LF_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1954_05 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD0LF_1LE0RB_0RG0LA_0RD1LB_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1954_06 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD0LF_1LE0RB_0RG0LA_0RD1LE_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1954_07 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD0LF_1LE0RB_0RG0LA_0RD1RC_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=110100 d1a=1101 *)
Lemma sbc7_1954_08 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD0LG_1LE1RA_---1LF_0LA0RF_0LF1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;1;0;1] [1;1;0;1;0;0] [0;1;1;0;1;1] [1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=110100 d1a=1101 *)
Lemma sbc7_1954_09 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD1LE_1LE1RA_0RG1LF_0LA0RF_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;1;0;1;0;1] [1;1;0;1;0;0] [0;1;1;0;1;1] [1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1954_10 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD1LF_1LE0RB_0RG0LA_0RG1RA_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_1954_11 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD1RD_0LE0RA_---1LF_1LB1LG_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LE_1LD1LD_0RE0LA_---1RF_1RB1RG_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1954_12 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD1RF_1LE0RB_0RG0LA_1LG1RD_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_1954_13 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD1RG_0LE0LA_0LB1LF_1LB1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LE_1LD1LG_0RE0RA_0RB1RF_1RB1RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_1954_14 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD1RG_0LE0LA_1LF1LF_1LB1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LE_1LD1LG_0RE0RA_1RF1RF_1RB1RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
