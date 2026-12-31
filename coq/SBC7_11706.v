(* SBC7_11706.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11706) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_11706_00 : ~halts (TM_from_str "1RB1RE_1LC---_1RC0LD_1LE1LC_1RF1RA_1RG0LA_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_11706_01 : ~halts (TM_from_str "1RB1RE_1LC---_1RC0LD_1LE1LC_1RF1RA_1RG1RF_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11706_02 : ~halts (TM_from_str "1RB1RE_1LC---_1RD1LB_0RF0LE_0RG0LC_0RA0LD_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11706_03 : ~halts (TM_from_str "1RB1RE_1LC---_1RD1LB_0RF0LE_0RG0LC_0RA0LD_0RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11706_04 : ~halts (TM_from_str "1RB1RE_1LC---_1RD1LB_0RF0LE_0RG0LC_0RA0LD_0RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11706_05 : ~halts (TM_from_str "1RB1RE_1LC---_1RD1LB_0RF0LE_0RG0LC_0RA0LD_1LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11706_06 : ~halts (TM_from_str "1RB1RE_1LC---_1RD1LB_0RF0LE_0RG0LC_0RA0RA_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11706_07 : ~halts (TM_from_str "1RB1RE_1LC---_1RD1LB_0RF0LE_0RG0LC_0RA0RA_0RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11706_08 : ~halts (TM_from_str "1RB1RE_1LC---_1RD1LB_0RF0LE_0RG0LC_0RA0RA_1LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11706_09 : ~halts (TM_from_str "1RB1RE_1LC---_1RD1LB_0RF0LE_0RG0LC_1LD0RA_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11706_10 : ~halts (TM_from_str "1RB1RE_1LC---_1RD1LB_0RF0LE_0RG0LC_1LD0RA_0RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11706_11 : ~halts (TM_from_str "1RB1RE_1LC---_1RD1LB_0RF0LE_0RG0LC_1LD0RA_0RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11706_12 : ~halts (TM_from_str "1RB1RE_1LC---_1RD1LB_0RF0LE_0RG0LC_1LD0RA_1LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_11706_13 : ~halts (TM_from_str "1RB1RE_1LC---_1RD1LC_0RB0LA_0LF1LG_0LC1LE_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1LD1RC_0LB0RA_0RF1RG_0RC1RE_1LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_11706_14 : ~halts (TM_from_str "1RB1RE_1LC---_1RD1LC_0RD0LA_0LF1LG_0LC1LE_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1LD1RC_0LD0RA_0RF1RG_0RC1RE_1LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.
