(* SBC7_4453.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4453) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_4453_00 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0LD_0LC---_1RF1LE_0LG0LB_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA0RD_0RC---_1LF1RE_0RG0RB_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_4453_01 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0LD_0LC---_1RF1LF_0LG0LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA0RD_0RC---_1LF1RF_0RG0RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_4453_02 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0LD_0LC---_1RF1LF_0LG0LG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA0RD_0RC---_1LF1RF_0RG0RG_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_4453_03 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0LD_0LC---_1RF1LF_0LG0RE_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA0RD_0RC---_1LF1RF_0RG0LE_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4453_04 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0LD_0LC---_1RF1LF_0LG0RE_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA0RD_0RC---_1LF1RF_0RG0LE_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4453_05 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0LD_0LC---_1RF1LF_0LG0RE_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA0RD_0RC---_1LF1RF_0RG0LE_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_4453_06 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0LD_0LC---_1RF1RF_0LG0LB_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA0RD_0RC---_1LF1LF_0RG0RB_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_4453_07 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0LD_0LC---_1RF1RF_0LG1LB_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA0RD_0RC---_1LF1LF_0RG1RB_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_4453_08 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0LD_0LC1LF_1RF0LB_1RA0RE_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_4453_09 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0LD_0RB---_0RA1RF_1LC0RA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA0RD_0LB---_0LA1LF_1RC0LA_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=111 *)
Lemma sbc7_4453_10 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0LD_0RB---_0RA1RF_1LC0RA_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA0RD_0LB---_0LA1LF_1RC0LA_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_4453_11 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0LD_1LA---_0LF1RE_0RB0RA_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA0RD_1RA---_0RF1LE_0LB0LA_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_4453_12 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0LD_1LA---_0LF1RE_0RB0RA_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA0RD_1RA---_0RF1LE_0LB0LA_1RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_4453_13 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0LD_1LA---_0LF1RE_0RG0RA_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA0RD_1RA---_0RF1LE_0LG0LA_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_4453_14 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0LD_1LA---_1LF1RE_1LA1RA_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA0RD_1RA---_1RF1LE_1RA1LA_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.
