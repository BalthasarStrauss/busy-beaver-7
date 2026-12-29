(* SBC7_6046.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6046) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6046_00 : ~halts (TM_from_str "1RB0RE_1RC0LC_0RD1LG_0LE1RB_0RF---_1LG1LC_0LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6046_01 : ~halts (TM_from_str "1RB0RE_1RC0LC_0RD1RE_1LE1RF_0LB0RC_1RG---_1RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011101 d1=001001 d1a=- *)
Lemma sbc7_6046_02 : ~halts (TM_from_str "1RB0RE_1RC0LC_1LB0RD_1RA---_1LF0RD_0LG1LG_1RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6046_03 : ~halts (TM_from_str "1RB0RE_1RC0LC_1LB1LD_0RE1RF_0RF0LC_0LA0RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6046_04 : ~halts (TM_from_str "1RB0RE_1RC0LC_1LB1RD_0LE---_1RF1LE_0RB1RG_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_6046_05 : ~halts (TM_from_str "1RB0RE_1RC0LC_1LD0RA_1LE0LD_0LA0LF_---0LG_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RC_1RD0LA_1RE0RD_0RA0RF_---0RG_1LC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6046_06 : ~halts (TM_from_str "1RB0RE_1RC0LC_1LD0RA_1LE0LD_0LA0LF_---1LG_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RC_1RD0LA_1RE0RD_0RA0RF_---1RG_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6046_07 : ~halts (TM_from_str "1RB0RE_1RC0LC_1LD0RA_1LE0LD_0LA0LF_---1LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RC_1RD0LA_1RE0RD_0RA0RF_---1RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6046_08 : ~halts (TM_from_str "1RB0RE_1RC0LC_1LD0RA_1LE0LD_0LA0LF_---1LG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RC_1RD0LA_1RE0RD_0RA0RF_---1RG_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6046_09 : ~halts (TM_from_str "1RB0RE_1RC0LC_1LD0RA_1LE0LD_0LA0LF_---1LG_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RC_1RD0LA_1RE0RD_0RA0RF_---1RG_0RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6046_10 : ~halts (TM_from_str "1RB0RE_1RC0LC_1LD0RA_1LE0LD_0LA0LF_---1LG_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RC_1RD0LA_1RE0RD_0RA0RF_---1RG_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_6046_11 : ~halts (TM_from_str "1RB0RE_1RC0LC_1LD0RA_1LE0LD_0LF0LG_1LA0LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RC_1RD0LA_1RE0RD_0RF0RG_1RA0RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6046_12 : ~halts (TM_from_str "1RB0RE_1RC0LC_1LD0RA_1LE0LD_0LF0LG_1LA1LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RC_1RD0LA_1RE0RD_0RF0RG_1RA1RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6046_13 : ~halts (TM_from_str "1RB0RE_1RC0LC_1LD0RA_1LE0LD_0LF0LG_1RB1LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RC_1RD0LA_1RE0RD_0RF0RG_1LB1RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6046_14 : ~halts (TM_from_str "1RB0RE_1RC0LC_1LD0RA_1LE0LD_0LF0LG_1RB1LF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RC_1RD0LA_1RE0RD_0RF0RG_1LB1RF_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
