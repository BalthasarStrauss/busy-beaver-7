(* SBC7_2351.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2351) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2351_00 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0LC_1LA1RD_0RF---_1RG0LG_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_2351_01 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0LD_1LA1LB_1RF1RD_1RG---_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [0;1;1;1;0;1] [0;0;1;0;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2351_02 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0LD_1LA1LB_1RF1RD_1RG---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_2351_03 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0LF_0LG1LB_1RA1LF_1LC0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_0RD0RF_0RG1RB_1LA1RF_1RC0RB_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_2351_04 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0LF_1LG1LB_1RA1LF_1LC0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_0RD0RF_1RG1RB_1LA1RF_1RC0RB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_2351_05 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0LG_0LE1LB_1RA1LF_1LC---_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_0RD0RG_0RE1RB_1LA1RF_1RC---_1RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2351_06 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0RD_1LA1RD_0RB0RF_0LC0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_2351_07 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0RD_1LA1RD_0RB0RF_0LC0RG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2351_08 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0RD_1LA1RD_0RB0RF_0LC0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2351_09 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0RD_1LA1RD_0RB0RF_0LC0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2351_10 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0RD_1LA1RD_0RB0RF_0LC1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_2351_11 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0RD_1LA1RD_0RB0RF_0LC1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_2351_12 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0RD_1LA1RD_0RB0RF_0LC1RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2351_13 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0RD_1LA1RD_0RB0RF_0LC1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_2351_14 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0RD_1LA1RD_0RB0RF_0LC1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.
