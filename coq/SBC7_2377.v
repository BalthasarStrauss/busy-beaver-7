(* SBC7_2377.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2377) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2377_00 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD0RE_1LA1RE_1LA1RG_0RB0LE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2377_01 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD0RE_1RG1RE_1LA0RG_0RB0LC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2377_02 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD0RE_1RG1RE_1LA0RG_0RB0LE_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2377_03 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD0RE_1RG1RE_1LA1RG_0RB0LE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=010010 d1a=- *)
Lemma sbc7_2377_04 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD0RF_1LE1LD_0LA0LG_1RA0RA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_0RD0LF_1RE1RD_0RA0RG_1LA0LA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_2377_05 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD1LB_1LG1RE_1LA---_1RD0RA_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_0RD1RB_1RG1LE_1RA---_1LD0LA_0RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [1;0;0;1;0;0] [1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2377_06 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD1RE_1LA1RD_0RF0LC_0RB0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2377_07 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD1RE_1LA1RD_0RF0LC_0RB1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2377_08 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD1RE_1LA1RD_0RF0LC_0RB1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_2377_09 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD1RE_1LA1RD_0RF0LD_0RB0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2377_10 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD1RE_1LA1RD_0RF0LD_0RB1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2377_11 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD1RE_1LA1RD_0RF0LF_0RB0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_2377_12 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD1RE_1LA1RD_0RF0RC_0RB0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2377_13 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD1RE_1LA1RD_0RF0RF_0RB0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2377_14 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD1RE_1LA1RD_0RF0RF_0RB1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
