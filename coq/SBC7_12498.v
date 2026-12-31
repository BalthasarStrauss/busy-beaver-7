(* SBC7_12498.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12498) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12498_00 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD1RA_0RC0LE_---1LF_0LA1LF_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_12498_01 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD1RA_0RF1LE_0LA0LD_0LA1RC_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12498_02 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD1RA_1LF0LE_0LA1LE_---0LC_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12498_03 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD1RA_1LF0LE_0LA1LE_---1RB_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12498_04 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD1RE_0LA1LD_0RF0RB_0RG0LC_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12498_05 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD1RG_---0LE_1LF0LE_0LA1LF_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12498_06 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD1RG_---0RE_1LE0LF_0LA1LF_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12498_07 : ~halts (TM_from_str "1RB1RG_1RC0RC_1RD1RA_0LE1LB_0LA0LF_0RG1LE_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12498_08 : ~halts (TM_from_str "1RB1RG_1RC0RC_1RD1RA_1LE---_1RD0LF_0LA1LF_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12498_09 : ~halts (TM_from_str "1RB1RG_1RC0RC_1RD1RA_1RE---_1LF0LE_0LA1LF_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12498_10 : ~halts (TM_from_str "1RB1RG_1RC0RC_1RD1RF_0LE---_0LA1LE_0RG0RB_0LC0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12498_11 : ~halts (TM_from_str "1RB1RG_1RC0RC_1RD1RF_0LE---_0LA1LE_0RG0RB_0LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12498_12 : ~halts (TM_from_str "1RB1RG_1RC0RC_1RD1RF_0LE---_0LA1LE_0RG0RB_0LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12498_13 : ~halts (TM_from_str "1RB1RG_1RC0RC_1RD1RG_0RE---_0LF0LF_0LA1LF_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12498_14 : ~halts (TM_from_str "1RB1RG_1RC0RC_1RD1RG_0RE---_1LF0LE_0LA1LF_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
