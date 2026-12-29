(* SBC7_3315.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3315) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3315_00 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD0RC_1LA0LF_1LD1LB_0LA0RF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1LD0LC_1RA0RF_1RD1RB_0RA0LF_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3315_01 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD0RC_1LA0LF_1LD1LB_0LA1RB_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1LD0LC_1RA0RF_1RD1RB_0RA1LB_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3315_02 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD0RC_1LA0LF_1LD1LB_0LA1RB_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1LD0LC_1RA0RF_1RD1RB_0RA1LB_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3315_03 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD0RD_1LA0RC_1LF1LB_0LA0LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1LD0LD_1RA0LC_1RF1RB_0RA0RF_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3315_04 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD1RA_0LA0RE_0RF0LB_1LD---_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3315_05 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD1RA_0LA0RE_0RF1RD_1LD---_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3315_06 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD1RA_0LA1RE_0RF0LB_1LD---_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3315_07 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD1RA_0LA1RE_0RF0LE_1LD---_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3315_08 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD1RA_0LA1RE_0RF1RD_1LD---_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_3315_09 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD1RF_0LA1RD_1RF0RA_1LB---_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RG_1LD1LF_0RA1LD_1LF0LA_1RB---_0RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3315_10 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD0RG_0RE---_1LF0LC_0LA0RB_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3315_11 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD0RG_0RE---_1LF0LC_0LA0RB_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3315_12 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD0RG_0RE---_1LF0LC_0LA0RB_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3315_13 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD0RG_0RE---_1LF1LC_0LA0RB_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3315_14 : ~halts (TM_from_str "1RB0LE_0RC0RA_0RD0RG_0LE0LC_1LF1LC_0LA0RB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.
