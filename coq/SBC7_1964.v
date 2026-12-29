(* SBC7_1964.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1964) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1964_00 : ~halts (TM_from_str "1RB0LC_0RC1RG_1RD0LF_1LE0RB_0RF0LA_0RD1RC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1964_01 : ~halts (TM_from_str "1RB0LC_0RC1RG_1RD0LF_1LE0RB_1LG0LA_0RE1RC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1964_02 : ~halts (TM_from_str "1RB0LC_0RC1RG_1RD0LF_1LE0RB_1RC0LA_0RE0LF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1964_03 : ~halts (TM_from_str "1RB0LC_0RC1RG_1RD0LF_1LE0RB_1RC0LA_0RE0LF_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1964_04 : ~halts (TM_from_str "1RB0LC_0RC1RG_1RD0LF_1LE0RB_1RC0LA_0RE1LB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1964_05 : ~halts (TM_from_str "1RB0LC_0RC1RG_1RD0LF_1LE0RB_1RC0LA_0RE1LB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1964_06 : ~halts (TM_from_str "1RB0LC_0RC1RG_1RD0LF_1LE0RB_1RC0LA_0RE1LG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1964_07 : ~halts (TM_from_str "1RB0LC_0RC1RG_1RD0LF_1LE0RB_1RC0LA_0RE1RC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1964_08 : ~halts (TM_from_str "1RB0LC_0RC1RG_1RD0LF_1LE0RB_1RC0LA_0RE1RC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=111101 d1=111100 d1a=- *)
Lemma sbc7_1964_09 : ~halts (TM_from_str "1RB0LC_0RC1RG_1RD1LE_1LC0RA_1RA1LF_0LD1LC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LG_1LD1RE_1RC0LA_1LA1RF_0RD1RC_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;0;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_1964_10 : ~halts (TM_from_str "1RB0LC_0RC1RG_1RD1LG_0RE---_0RF0RD_1LB1RC_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1964_11 : ~halts (TM_from_str "1RB0LC_0RC1RG_1RD1RE_0LE1LE_0RF1LD_0LA0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_1964_12 : ~halts (TM_from_str "1RB0LC_1LA---_0LD0LE_1RE0LA_0RF1LA_1RG0RE_1LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1964_13 : ~halts (TM_from_str "1RB0LC_1LA---_0LD0LG_1LE0RF_0RD1LG_1RD1RF_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_0RD0RG_1RE0LF_0LD1RG_1LD1LF_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1964_14 : ~halts (TM_from_str "1RB0LC_1LA---_0LD0LG_1RE1LF_0RF0LA_1LC0RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_0RD0RG_1LE1RF_0LF0RA_1RC0LC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.
