(* SBC7_6075.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6075) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_6075_00 : ~halts (TM_from_str "1RB0RE_1RC1LB_1RD0RF_0LE1RG_1RA0LB_---1LE_0LF0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_6075_01 : ~halts (TM_from_str "1RB0RE_1RC1LB_1RD1RA_0LE0RF_1RF0LB_1LD1LG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_6075_02 : ~halts (TM_from_str "1RB0RE_1RC1LB_1RD1RA_0LE0RG_0RF0LB_1RA---_1LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_6075_03 : ~halts (TM_from_str "1RB0RE_1RC1LB_1RD1RA_0LE0RG_0RF0LB_1RA---_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_6075_04 : ~halts (TM_from_str "1RB0RE_1RC1LB_1RD1RA_0LE0RG_1RF0LB_1LD---_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6075_05 : ~halts (TM_from_str "1RB0RE_1RC1LB_1RD1RA_1RE0RC_0LF0LB_1LE1RG_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_6075_06 : ~halts (TM_from_str "1RB0RE_1RC1LB_1RD1RF_0LE0RG_1RG0LB_---0RE_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_6075_07 : ~halts (TM_from_str "1RB0RE_1RC1LB_1RD1RF_0LE0RG_1RG0LB_---1LG_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6075_08 : ~halts (TM_from_str "1RB0RE_1RC1LC_0LB0LD_1RE1LD_1RA1RF_0RG0RC_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_6075_09 : ~halts (TM_from_str "1RB0RE_1RC1LC_0LB0LD_1RE1LD_1RA1RF_1RG0RC_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F C (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6075_10 : ~halts (TM_from_str "1RB0RE_1RC1LC_0LB0LD_1RE1LD_1RA1RF_1RG0RC_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6075_11 : ~halts (TM_from_str "1RB0RE_1RC1LC_0LD1LF_1RG1RE_1LD0LB_0LD---_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6075_12 : ~halts (TM_from_str "1RB0RE_1RC1LC_0LD1LF_1RG1RE_1LD0LB_0RB---_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6075_13 : ~halts (TM_from_str "1RB0RE_1RC1LC_0LD1RF_1RG1RE_1LD0LB_---1LB_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6075_14 : ~halts (TM_from_str "1RB0RE_1RC1LC_1LD0LF_---1RA_0RF1RE_1LG0LB_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RC_1RD0RF_---1LA_0LF1LE_1RG0RB_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
