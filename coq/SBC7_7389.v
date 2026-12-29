(* SBC7_7389.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7389) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_7389_00 : ~halts (TM_from_str "1RB1LC_0LA0RC_0LD1RF_1RE1LB_1RC0RA_0RB1RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7389_01 : ~halts (TM_from_str "1RB1LC_0LA0RC_0RD---_1LG1RE_1RF0LF_0RD1LG_0LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7389_02 : ~halts (TM_from_str "1RB1LC_0LA0RC_0RD0RB_1LF1RE_1RC0LG_0LE---_0RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_7389_03 : ~halts (TM_from_str "1RB1LC_0LA0RC_0RD1RB_1RE0LE_0LF0RG_1LD1RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_7389_04 : ~halts (TM_from_str "1RB1LC_0LA0RC_1LD1RF_0LE0RG_1RA1LC_0RD0RC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_7389_05 : ~halts (TM_from_str "1RB1LC_0LA0RC_1LD1RF_1LE1LG_1RB0LG_0RE1LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LC_1RD1LF_1RE1RG_1LB0RG_0LE1RB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_7389_06 : ~halts (TM_from_str "1RB1LC_0LA0RD_0LD0LA_1RE0RG_1RB0RF_0RB0RD_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_7389_07 : ~halts (TM_from_str "1RB1LC_0LA0RD_0LD0LA_1RE0RG_1RB0RF_0RB1RD_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_7389_08 : ~halts (TM_from_str "1RB1LC_0LA0RD_0LD0LA_1RE1RG_1RB0RF_0RB0RD_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_7389_09 : ~halts (TM_from_str "1RB1LC_0LA0RD_0LD0LA_1RE1RG_1RB0RF_0RB1LF_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_7389_10 : ~halts (TM_from_str "1RB1LC_0LA0RD_0LD0LA_1RE1RG_1RB0RF_0RB1RD_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7389_11 : ~halts (TM_from_str "1RB1LC_0LA0RD_0LD0RG_1RE1RF_0RA1RB_0LC---_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_7389_12 : ~halts (TM_from_str "1RB1LC_0LA0RD_0LD1LF_1RE0LE_0RB0RG_1LD---_1RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_0RD1RF_1LE0RE_0LB0LG_1RD---_1LE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_7389_13 : ~halts (TM_from_str "1RB1LC_0LA0RD_0LD1LF_1RE0LF_0RB0RD_1LG---_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_0RD1RF_1LE0RF_0LB0LD_1RG---_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_7389_14 : ~halts (TM_from_str "1RB1LC_0LA0RD_0RB---_1RE0LG_1LF0RG_1LD0LF_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LD_0LB---_1LE0RG_1RF0LG_1RD0RF_1RF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
