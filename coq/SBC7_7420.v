(* SBC7_7420.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7420) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7420_00 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE0LA_0RF0RD_1LC1RA_0LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7420_01 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE0LA_0RF0RD_1LC1RA_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7420_02 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE0LA_0RF0RD_1LC1RA_0LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7420_03 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE0LA_0RF0RD_1LC1RA_0LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7420_04 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE0LA_0RF0RD_1LC1RA_0LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7420_05 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE0LA_0RF0RD_1LC1RA_1RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7420_06 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE0LA_0RF0RD_1RG1RA_0LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7420_07 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE0LA_0RF0RD_1RG1RA_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7420_08 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE0LA_0RF0RD_1RG1RA_0LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7420_09 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE0LA_0RF0RD_1RG1RA_0LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7420_10 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE0LA_0RF0RD_1RG1RA_0LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_7420_11 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE0LA_0RF1RB_1LC1RA_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_7420_12 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE0LA_0RF1RD_1LC1RA_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7420_13 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE0LG_0RF0RD_1LC1RA_0LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7420_14 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE0LG_0RF0RD_1LC1RA_0LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.
