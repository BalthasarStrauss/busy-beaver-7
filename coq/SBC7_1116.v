(* SBC7_1116.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1116) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_1116_00 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0RA_1LD1LE_1LF1LB_0LG0LF_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1LD0LA_1RD1RE_1RF1RB_0RG0RF_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1116_01 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0RA_1LD1LE_1LF1LB_0LG0RD_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1LD0LA_1RD1RE_1RF1RB_0RG0LD_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_1116_02 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0RA_1LD1LE_1LF1LB_0LG1LF_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1LD0LA_1RD1RE_1RF1RB_0RG1RF_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1116_03 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0RA_1LE1LC_0RD0LF_1LG0RA_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1LD0LA_1RE1RC_0LD0RF_1RG0LA_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1116_04 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0RA_1LE1LC_0RD0LF_1LG0RE_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1LD0LA_1RE1RC_0LD0RF_1RG0LE_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1116_05 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0RA_1LE1LC_0RD0LF_1LG1LB_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1LD0LA_1RE1RC_0LD0RF_1RG1RB_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1116_06 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0RA_1LE1LC_1RB0LF_1LG1LB_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1LD0LA_1RE1RC_1LB0RF_1RG1RB_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_1116_07 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0RA_1LE1LF_1RB0LF_1LG1LB_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1LD0LA_1RE1RF_1LB0RF_1RG1RB_0RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1116_08 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0RE_1LE1LF_1RB0LF_1LG0RA_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1LD0LE_1RE1RF_1LB0RF_1RG0LA_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_1116_09 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0RF_1LE0LG_1LF0LD_0RA1RE_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1LD0LF_1RE0RG_1RF0RD_0LA1LE_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_1116_10 : ~halts (TM_from_str "1RB0LA_0RC---_1RD1LE_0RE0LA_1LF0RG_0LC0LG_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1LD1RE_0LE0RA_1RF0LG_0RC0RG_0RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_1116_11 : ~halts (TM_from_str "1RB0LA_0RC---_1RD1LE_0RE0LF_1LF0RG_0LC0LD_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1LD1RE_0LE0RF_1RF0LG_0RC0RD_1LA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1116_12 : ~halts (TM_from_str "1RB0LA_0RC0LA_0LD0RG_1LE0RB_1RC0LF_0RC0RA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1116_13 : ~halts (TM_from_str "1RB0LA_0RC0LB_1LD1RG_0LE0RF_1RF0LB_0RC---_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1116_14 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1RE_0LE---_0RF1LF_1LG0RB_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
