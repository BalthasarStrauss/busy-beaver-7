(* SBC7_9406.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9406) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9406_00 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RG_0LA---_0LF0RB_0RC0LD_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LG_0RA---_0RF0LB_0LC0RD_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9406_01 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RG_0LA---_0LF0RB_0RC0LD_0RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LG_0RA---_0RF0LB_0LC0RD_0LC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9406_02 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RG_0LA---_0LF0RB_0RC0LD_0RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LG_0RA---_0RF0LB_0LC0RD_0LC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9406_03 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RG_0LA---_0LF0RB_0RG0LD_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LG_0RA---_0RF0LB_0LG0RD_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9406_04 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RG_0LA---_0LF0RB_0RG0LD_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LG_0RA---_0RF0LB_0LG0RD_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9406_05 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RG_0LA---_0LF0RC_0RC0LD_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LG_0RA---_0RF0LC_0LC0RD_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9406_06 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RG_0LA---_0LF0RC_0RG0LD_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LG_0RA---_0RF0LC_0LG0RD_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9406_07 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RG_0LA0RD_0LF---_1LC0LD_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LG_0RA0LD_0RF---_1RC0RD_0RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_9406_08 : ~halts (TM_from_str "1RB1LE_0RC1RB_1RD---_0LA1RF_0LF0RB_0LA0RG_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1LD---_0RA1LF_0RF0LB_0RA0LG_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_9406_09 : ~halts (TM_from_str "1RB1LE_0RC1RB_1RD---_0LA1RF_0LF0RB_0LA0RG_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1LD---_0RA1LF_0RF0LB_0RA0LG_1RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=0111 *)
Lemma sbc7_9406_10 : ~halts (TM_from_str "1RB1LE_0RC1RB_1RD---_1LA1RF_0LF0RB_0LA0RG_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1LD---_1RA1LF_0RF0LB_0RA0LG_1RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] [0;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_9406_11 : ~halts (TM_from_str "1RB1LE_0RC1RB_1RD0RA_1RE0LA_0LF---_0LG1LC_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_9406_12 : ~halts (TM_from_str "1RB1LE_0RC1RB_1RD0RG_0LA1RD_0LF0RB_0LA1LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1LD0LG_0RA1LD_0RF0LB_0RA1RF_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_9406_13 : ~halts (TM_from_str "1RB1LE_0RC1RB_1RD1LF_1LA0RA_1LC0LG_0LD0LE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LB_1LD1RF_1RA0LA_1RC0RG_0RD0RE_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9406_14 : ~halts (TM_from_str "1RB1LE_0RC1RC_0LD0LE_1LA0RF_1LC1LG_1RD1RF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LC_0RD0RE_1RA0LF_1RC1RG_1LD1LF_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
