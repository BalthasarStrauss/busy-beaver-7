(* SBC7_4220.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4220) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4220_00 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD1RG_1RE1RE_0LA---_1RD1LA_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4220_01 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LB1RD_1RE0RC_1RF1LA_1LE1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4220_02 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LB1RD_1RE0RC_1RF1LG_1LE---_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4220_03 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LB1RD_1RE0RC_1RF1LG_1LE---_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4220_04 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LD0RB_---0LE_1LA0RB_0LG0LC_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RB_1RD0LB_---0RE_1RA0LB_0RG0RC_1RE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4220_05 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LD0RB_---0LE_1LA1LB_0LD0LG_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RB_1RD0LB_---0RE_1RA1RB_0RD0RG_1RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4220_06 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LD0RB_---0LE_1LF1LA_1RB0LG_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RB_1RD0LB_---0RE_1RF1RA_1LB0RG_0RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4220_07 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LD0RB_0LA1RE_1LA0LD_1LE1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RB_1RD0LB_0RA1LE_1RA0RD_1RE1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4220_08 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LD0RB_0LA1RE_1LA0LD_1LE1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1RB_1RD0LB_0RA1LE_1RA0RD_1RE1RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4220_09 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD0RE_1RE0LF_0LA0LG_0RC1LA_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4220_10 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD0RE_1RE0LF_0LA1LF_1RG1LA_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4220_11 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD0RE_1RE1RE_0LA0LG_0RC1LA_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4220_12 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD0RE_1RE1RE_0LA1LF_1RG1LA_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4220_13 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD1RE_1RE1RG_1LA0RC_0RE0LE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4220_14 : ~halts (TM_from_str "1RB0LF_1RC1LB_1RD1RE_1RE1RG_1LA0RC_0RE0LE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
