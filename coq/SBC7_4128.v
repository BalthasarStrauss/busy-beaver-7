(* SBC7_4128.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4128) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=110110 d1a=1 *)
Lemma sbc7_4128_00 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_1LE1RA_0LA0RA_1LG1LE_0LA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_4128_01 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_1LE1RA_0LA0RE_1LE1LG_0LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=110110 d1a=1 *)
Lemma sbc7_4128_02 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_1LE1RA_0LA0RE_1LE1LG_0LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_4128_03 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_1LE1RA_0LA0RE_1LE1LG_0LA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=110110 d1a=1 *)
Lemma sbc7_4128_04 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_1LE1RA_0LA1LC_0LG1LE_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_4128_05 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_1LE1RA_0LA1LC_1LG1LE_0LA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_4128_06 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_1LE1RA_0LA1LG_0LG1LE_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_4128_07 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_1LE1RA_0LA1RA_0LG1LE_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_4128_08 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_1LE1RA_0LA1RA_1LG1LE_0LA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4128_09 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_1RE0RA_1LD1LD_1LG0LD_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4128_10 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_1RE0RA_1LD1LD_1LG0LF_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4128_11 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_1RE0RA_1LD1LD_1LG1LD_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4128_12 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_1RE0RA_1LD1LD_1LG1RG_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_4128_13 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RD_1RE0LF_0RF0RG_1LG0RB_0LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_4128_14 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RD_1RE0LF_0RF1RB_1LG0RB_0LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
