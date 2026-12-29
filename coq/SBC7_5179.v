(* SBC7_5179.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5179) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=6 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_5179_00 : ~halts (TM_from_str "1RB0RC_0RC0LE_1RD0LG_1LE0RA_0RG0LF_1LC---_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RE_1LD0RG_1RE0LA_0LG0RF_1RC---_1RE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_5179_01 : ~halts (TM_from_str "1RB0RC_0RC0LE_1RD0LG_1LE0RA_1LC1LF_0RB---_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RE_1LD0RG_1RE0LA_1RC1RF_0LB---_1RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1000 d1a=- *)
Lemma sbc7_5179_02 : ~halts (TM_from_str "1RB0RC_0RC0LE_1RD1RG_1LE1LG_0LF0LE_1RG1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RE_1LD1LG_1RE1RG_0RF0RE_1LG1RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5179_03 : ~halts (TM_from_str "1RB0RC_0RC0LF_0LD1RF_1LE---_0LA1LB_0RG0RD_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5179_04 : ~halts (TM_from_str "1RB0RC_0RC0LF_0LD1RF_1LE---_0LA1LB_0RG0RD_1LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5179_05 : ~halts (TM_from_str "1RB0RC_0RC0LF_0LD1RF_1LE---_0LA1RF_0RG0RD_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5179_06 : ~halts (TM_from_str "1RB0RC_0RC0LF_0LD1RF_1LE---_0LA1RF_0RG0RD_1LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5179_07 : ~halts (TM_from_str "1RB0RC_0RC0LF_0LD1RF_1LE0RB_0LA1LB_0RD0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5179_08 : ~halts (TM_from_str "1RB0RC_0RC0LF_0LD1RF_1LE0RB_0LA1LB_0RD0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5179_09 : ~halts (TM_from_str "1RB0RC_0RC0LF_0LD1RF_1LE0RB_0LA1LB_0RD0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5179_10 : ~halts (TM_from_str "1RB0RC_0RC0LF_0LD1RF_1LE0RB_0LA1LB_0RD1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5179_11 : ~halts (TM_from_str "1RB0RC_0RC0LF_0LD1RF_1LE0RB_0LA1RF_0RD0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5179_12 : ~halts (TM_from_str "1RB0RC_0RC0LF_0LD1RF_1LE0RB_0LA1RF_0RD0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5179_13 : ~halts (TM_from_str "1RB0RC_0RC0LF_0LD1RF_1LE0RB_0LA1RF_0RD1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5179_14 : ~halts (TM_from_str "1RB0RC_0RC0LF_0RD1RC_1LD1LE_1LA0LG_---1LB_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC0RF_0LD1LC_1RD1RE_1RA0RG_---1RB_1RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
