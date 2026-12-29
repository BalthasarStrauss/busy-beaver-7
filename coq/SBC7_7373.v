(* SBC7_7373.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7373) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7373_00 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LG_1RF0RE_0RD0RG_1RG0RA_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7373_01 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LG_1RF0RE_0RD1LC_1RG0RA_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7373_02 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LG_1RF0RE_0RD1RB_1RG0RA_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7373_03 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LG_1RF0RE_0RD1RG_1RG0RA_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_7373_04 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LG_1RF1RE_0RD0RB_1RG0RA_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_7373_05 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LG_1RF1RE_0RD0RG_1RG0RA_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_7373_06 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LG_1RF1RE_0RD1LC_1RG0RA_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_7373_07 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LG_1RF1RE_0RD1RB_1RG0RA_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_7373_08 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LG_1RF1RE_0RD1RG_1LA0RA_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_7373_09 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LG_1RF1RE_0RD1RG_1LD0RA_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_7373_10 : ~halts (TM_from_str "1RB1LC_0LA---_1RD0LG_1RF1RE_0RD1RG_1RG0RA_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7373_11 : ~halts (TM_from_str "1RB1LC_0LA---_1RD1LD_1LE0LC_1RF1LE_0RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100101 d1=100100 d1a=1001 *)
Lemma sbc7_7373_12 : ~halts (TM_from_str "1RB1LC_0LA---_1RD1LD_1LG0RE_0RF0LE_1RD0LD_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1LD1RD_1RG0LE_0LF0RE_1LD0RD_1LE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7373_13 : ~halts (TM_from_str "1RB1LC_0LA---_1RD1LD_1RE0LC_1RF1LE_0RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7373_14 : ~halts (TM_from_str "1RB1LC_0LA---_1RD1LF_0RE0RD_1RA1RG_0LC0LD_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
