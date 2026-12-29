(* SBC7_563.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 563) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_563_00 : ~halts (TM_from_str "1RB---_1LB0LC_1LD0LC_1RE0RG_1LD0RF_1RD1RA_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_563_01 : ~halts (TM_from_str "1RB---_1LB0LC_1LD0LD_0RE1LF_0LC1RF_0RG0LG_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0RC_1RD0RD_0LE1RF_0RC1LF_0LG0RG_1LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_563_02 : ~halts (TM_from_str "1RB---_1LB0LC_1LD0LE_1RE0LC_0LA0RF_1RG1RA_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_563_03 : ~halts (TM_from_str "1RB---_1LB0LC_1LD0LG_0RE0RG_0LA1RF_1RD1RA_0RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_563_04 : ~halts (TM_from_str "1RB---_1LB0LC_1LD1RE_1RB0LG_0RF0LB_1RB0RA_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0RC_1RD1LE_1LB0RG_0LF0RB_1LB0LA_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_563_05 : ~halts (TM_from_str "1RB---_1LB0LC_1LD1RE_1RB0LG_0RF0LB_1RB0RA_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0RC_1RD1LE_1LB0RG_0LF0RB_1LB0LA_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_563_06 : ~halts (TM_from_str "1RB---_1LB0LC_1LD1RE_1RB0LG_0RF0LB_1RB0RA_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0RC_1RD1LE_1LB0RG_0LF0RB_1LB0LA_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_563_07 : ~halts (TM_from_str "1RB---_1LB0LC_1LD1RE_1RB0LG_0RF0LB_1RB0RA_1LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0RC_1RD1LE_1LB0RG_0LF0RB_1LB0LA_1RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_563_08 : ~halts (TM_from_str "1RB---_1LB0LC_1LD1RF_1RE0RF_0LC0RA_0RG0LA_0RE0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=0110 d1a=1 *)
Lemma sbc7_563_09 : ~halts (TM_from_str "1RB---_1LB0LC_1LD1RG_0LE0LD_1RF0LC_0RC0RA_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0RC_1RD1LG_0RE0RD_1LF0RC_0LC0LA_0RG0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_563_10 : ~halts (TM_from_str "1RB---_1LB0LC_1LD1RG_0LE0RF_1RF1LD_0RC0LC_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_563_11 : ~halts (TM_from_str "1RB---_1LB0LC_1LD1RG_1RE0LE_1LC0RF_1RB0RA_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0RC_1RD1LG_1LE0RE_1RC0LF_1LB0LA_0LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_563_12 : ~halts (TM_from_str "1RB---_1LB0LC_1RD0LC_1LE0RF_1RG0LF_0RG0RA_0LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_563_13 : ~halts (TM_from_str "1RB---_1LB0LC_1RD0LD_0RE0LA_0LA1RF_0RG1RA_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_563_14 : ~halts (TM_from_str "1RB---_1LB0LC_1RD0LD_0RE0LA_0LA1RF_0RG1RD_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
