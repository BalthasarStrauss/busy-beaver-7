(* SBC7_4251.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4251) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_4251_00 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0LB_1RE0LC_1LA0RA_0LA0LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_4251_01 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0LB_1RE0LF_1LA0RA_0LA0LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_4251_02 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0LB_1RE0LF_1LA0RA_0LD0LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_4251_03 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0LB_1RE1RE_1LA0RA_0LA0LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_4251_04 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0LB_1RE1RF_1LA0RA_0LA0LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4251_05 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0LE_0LE0RB_1LA1RE_1LD0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4251_06 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0LG_0LE0RB_1LA---_1LD0RG_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4251_07 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0LG_0LE0RB_1LA---_1LD0RG_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=100100 d1a=1 *)
Lemma sbc7_4251_08 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RB_1LE0RA_0LA0RC_0RG1RC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4251_09 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RB_1LE0RA_0LA0RC_1LE1RC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=101001 d1a=- *)
Lemma sbc7_4251_10 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RB_1LE1RA_0LA0RC_1LE0LC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_4251_11 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RB_1LE1RA_0LA0RC_1LE0LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_4251_12 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RB_1LE1RA_0LA0RC_1LE0LC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=110110 d1a=1 *)
Lemma sbc7_4251_13 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RB_1LE1RA_0LA0RE_1LE0LC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4251_14 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RD_0LE0RB_1LA---_1LD0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
