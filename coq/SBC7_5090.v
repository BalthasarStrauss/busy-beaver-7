(* SBC7_5090.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5090) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5090_00 : ~halts (TM_from_str "1RB0RC_0LA0LD_0RD---_1RE1RA_1LF0RB_1LB0LG_0LF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_0LD---_1LE1LA_1RF0LB_1RB0RG_0RF1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5090_01 : ~halts (TM_from_str "1RB0RC_0LA0LD_0RD1LB_1RE1LD_1LF0RC_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_0LD1RB_1LE1RD_1RF0LC_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5090_02 : ~halts (TM_from_str "1RB0RC_0LA0LD_1LD0LB_1LE---_1RF0LB_1RG0RF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_5090_03 : ~halts (TM_from_str "1RB0RC_0LA0LD_1LD0RE_1LE---_0LF1RG_1RG1LC_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_1RD0LE_1RE---_0RF1LG_1LG1RC_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5090_04 : ~halts (TM_from_str "1RB0RC_0LA0LD_1LD0RE_1LE---_1RF0LB_1RG0RF_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5090_05 : ~halts (TM_from_str "1RB0RC_0LA0LD_1LD1RF_0LE1RG_1RF1LC_0RC1LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_1RD1LF_0RE1LG_1LF1RC_0LC1RA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5090_06 : ~halts (TM_from_str "1RB0RC_0LA0LD_1RD---_1LE0RA_0LF0LE_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_1LD---_1RE0LA_0RF0RE_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5090_07 : ~halts (TM_from_str "1RB0RC_0LA0LD_1RD---_1LE0RA_0LF0LE_1LB1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_1LD---_1RE0LA_0RF0RE_1RB1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5090_08 : ~halts (TM_from_str "1RB0RC_0LA0LD_1RD---_1LE0RA_0LF0LE_1LB1LG_0RG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_1LD---_1RE0LA_0RF0RE_1RB1RG_0LG0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5090_09 : ~halts (TM_from_str "1RB0RC_0LA0LD_1RD---_1LE0RA_0LF0LE_1LB1LG_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_1LD---_1RE0LA_0RF0RE_1RB1RG_1LF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5090_10 : ~halts (TM_from_str "1RB0RC_0LA0LD_1RD---_1LE0RA_0LF0LE_1LB1RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_1LD---_1RE0LA_0RF0RE_1RB1LG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5090_11 : ~halts (TM_from_str "1RB0RC_0LA0LD_1RD---_1LE0RA_0LF0LE_1LB1RG_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_1LD---_1RE0LA_0RF0RE_1RB1LG_0RG0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5090_12 : ~halts (TM_from_str "1RB0RC_0LA0LD_1RD---_1LE0RA_0LF0LE_1LB1RG_0RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_1LD---_1RE0LA_0RF0RE_1RB1LG_0LG0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5090_13 : ~halts (TM_from_str "1RB0RC_0LA0LD_1RD---_1LE0RA_0LF0LE_1LB1RG_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_1LD---_1RE0LA_0RF0RE_1RB1LG_1RF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=001101 d1a=001 *)
Lemma sbc7_5090_14 : ~halts (TM_from_str "1RB0RC_0LA0LD_1RD---_1LE0RA_0LF0LE_1LB1RG_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0RD_1LD---_1RE0LA_0RF0RE_1RB1LG_1RF0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.
