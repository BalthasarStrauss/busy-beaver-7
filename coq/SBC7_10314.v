(* SBC7_10314.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10314) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10314_00 : ~halts (TM_from_str "1RB1LG_0RC1LG_0RD1RB_1LE1RB_0LF---_0LA0LE_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RG_0LD1LB_1RE1LB_0RF---_0RA0RE_1RE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10314_01 : ~halts (TM_from_str "1RB1LG_0RC1LG_0RD1RB_1LE1RB_0LF---_0LA0LE_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RG_0LD1LB_1RE1LB_0RF---_0RA0RE_1RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10314_02 : ~halts (TM_from_str "1RB1LG_0RC1LG_0RD1RB_1LE1RB_0LF---_0LA0LE_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RG_0LD1LB_1RE1LB_0RF---_0RA0RE_1RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10314_03 : ~halts (TM_from_str "1RB1LG_0RC1LG_1LB0RD_1LE1RB_0LF---_0LA0LE_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RG_1RB0LD_1RE1LB_0RF---_0RA0RE_1RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10314_04 : ~halts (TM_from_str "1RB1LG_0RC1LG_1LB0RD_1LE1RB_0LF---_0LA0LE_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RG_1RB0LD_1RE1LB_0RF---_0RA0RE_1RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10314_05 : ~halts (TM_from_str "1RB1LG_0RC1LG_1LC1RD_0RF1RE_1RA1LF_---0RB_0LA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10314_06 : ~halts (TM_from_str "1RB1LG_0RC1LG_1LD1RB_0RE0LF_0LB1LF_0LA---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RG_1RD1LB_0LE0RF_0RB1RF_0RA---_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10314_07 : ~halts (TM_from_str "1RB1LG_0RC1LG_1LD1RB_0RE0LF_1LD1LF_0LA---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RG_1RD1LB_0LE0RF_1RD1RF_0RA---_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10314_08 : ~halts (TM_from_str "1RB1LG_0RC1LG_1LD1RB_0RE0LF_1LF0LD_0LA---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RG_1RD1LB_0LE0RF_1RF0RD_0RA---_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10314_09 : ~halts (TM_from_str "1RB1LG_0RC1LG_1LD1RB_0RE0LF_1LF1LF_0LA---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RG_1RD1LB_0LE0RF_1RF1RF_0RA---_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10314_10 : ~halts (TM_from_str "1RB1LG_0RC1LG_1LD1RD_0RE0LB_1RB0LF_1LA---_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RG_1RD1LD_0LE0RB_1LB0RF_1RA---_0RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10314_11 : ~halts (TM_from_str "1RB1LG_0RC1LG_1LD1RE_0LE---_0RF0RD_1LG0RB_0LA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10314_12 : ~halts (TM_from_str "1RB1LG_0RC1LG_1LD1RE_0LE---_0RF0RD_1RG0RB_0LA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10314_13 : ~halts (TM_from_str "1RB1LG_0RC1LG_1LD1RF_1LE---_0RB0LF_0RE0RD_0LA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10314_14 : ~halts (TM_from_str "1RB1LG_0RC1LG_1LD1RF_1LE---_0RB0LF_0RE0RD_0LA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
