(* SBC7_4655.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4655) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_4655_00 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LC1RD_0RF0LE_0LA1LE_0RG1RB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RD_1RC1LD_0LF0RE_0RA1RE_0LG1LB_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [0;0;1;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_4655_01 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LC1RD_0RF0LE_0LA1LE_1RG1RB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RD_1RC1LD_0LF0RE_0RA1RE_1LG1LB_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [0;0;1;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_4655_02 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LC1RD_0RF0LE_0LA1LE_1RG1RB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RD_1RC1LD_0LF0RE_0RA1RE_1LG1LB_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [0;0;1;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_4655_03 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LC1RD_1RF0LE_0LA1LE_0RG0LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RD_1RC1LD_1LF0RE_0RA1RE_0LG0RA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [0;0;1;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_4655_04 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LC1RD_1RF0LE_0LA1LE_0RG0LA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RD_1RC1LD_1LF0RE_0RA1RE_0LG0RA_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [0;0;1;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_4655_05 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LC1RD_1RF0LE_0LA1LE_1RG0LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RD_1RC1LD_1LF0RE_0RA1RE_1LG0RA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [0;0;1;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_4655_06 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LD0RA_1LE0LG_0LF0RF_1RB0LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RD_1RD0LA_1RE0RG_0RF0LF_1LB0RC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101100 d1=100100 d1a=1001 *)
Lemma sbc7_4655_07 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LD0RG_0LE0RA_1RA0LF_1LD1RD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4655_08 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LD1LD_1LE1RF_1RA0LC_---0RG_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_4655_09 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LD1RF_0LE0RA_0LG0LF_0RE0LB_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4655_10 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LD1RF_0LE1LG_0LF0RD_1RA0LB_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_4655_11 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LD1RF_0LE1LG_0LF0RD_1RA0LB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_4655_12 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LD1RG_0LE1LA_1RG0LF_0LB---_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_4655_13 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LD1RG_0LE1LA_1RG0LF_0LB---_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_4655_14 : ~halts (TM_from_str "1RB0RA_0RC1LD_1LD1RG_0LE1LA_1RG0LF_0LB---_1LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [1;0;1] 15000%N. Qed.
