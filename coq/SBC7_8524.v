(* SBC7_8524.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8524) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_8524_00 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RG_1LE1RA_0LF1RG_0LA0LA_1RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8524_01 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RG_1LE1RA_0LF1RG_0LA0RB_0LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8524_02 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RG_1LE1RA_0LF1RG_0LA0RB_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8524_03 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RG_1LE1RA_0LF1RG_0LA0RB_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_8524_04 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RG_1LE1RA_0LF1RG_0LA0RB_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=100100 d1a=1001 *)
Lemma sbc7_8524_05 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RG_1LE1RA_0LF1RG_0LA0RB_0RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;0;0] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=001 *)
Lemma sbc7_8524_06 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RG_1LE1RA_0LF1RG_0LA0RB_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_8524_07 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RG_1LE1RA_0LF1RG_0LA0RE_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_8524_08 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RG_1LE1RA_0LF1RG_0LA0RE_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_8524_09 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RG_1LE1RA_0LF1RG_0LA0RE_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8524_10 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RG_1LE1RA_0LF1RG_0LA1LD_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_8524_11 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RG_1LE1RA_0LF1RG_0LA1LE_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_8524_12 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RG_1LE1RA_0LF1RG_0LA1RD_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8524_13 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RG_1LE1RA_0LF1RG_0LA1RF_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_8524_14 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0RG_1LE1RA_0LF1RG_1RE0LA_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.
