(* SBC7_7421.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7421) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7421_00 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE0LG_0RF0RD_1RG1RA_0LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7421_01 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE0LG_0RF0RD_1RG1RA_0LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7421_02 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE0RB_0RF0RD_1LC1RA_0LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7421_03 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE0RB_0RF0RD_1RG1RA_0LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7421_04 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE0RB_1LF1RG_0LA0RD_0RF1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7421_05 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE0RB_1LF1RG_0LA0RD_0RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7421_06 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE0RC_0RF0RD_1LC1RA_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7421_07 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE0RC_0RF0RD_1LC1RA_0LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_7421_08 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE0RC_0RF0RD_1LC1RA_1RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7421_09 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE0RC_0RF0RD_1RG1RA_0LA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7421_10 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE0RC_0RF0RD_1RG1RA_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7421_11 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE0RC_0RF0RD_1RG1RA_0LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7421_12 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE0RC_0RF0RD_1RG1RA_0LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7421_13 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE0RC_0RF0RD_1RG1RA_0LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_7421_14 : ~halts (TM_from_str "1RB1LC_0LC---_0LG1RD_0RE0RC_0RF0RG_1LC1RA_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.
