(* SBC7_11534.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11534) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_11534_00 : ~halts (TM_from_str "1RB1RE_0LC1LB_0LD1LB_1RD1RE_0RA0RF_0LE0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_11534_01 : ~halts (TM_from_str "1RB1RE_0LC1LB_0LD1LB_1RD1RE_0RA0RF_1LB0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_11534_02 : ~halts (TM_from_str "1RB1RE_0LC1LB_0LD1LB_1RD1RE_0RA0RF_1LB0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_11534_03 : ~halts (TM_from_str "1RB1RE_0LC1LB_0LD1LB_1RD1RE_0RA0RF_1RB0RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_11534_04 : ~halts (TM_from_str "1RB1RE_0LC1LB_0LD1LB_1RD1RE_0RA0RF_1RB0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_11534_05 : ~halts (TM_from_str "1RB1RE_0LC1LB_0LD1LB_1RD1RE_0RA0RF_1RC0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_11534_06 : ~halts (TM_from_str "1RB1RE_0LC1LB_0LD1LB_1RE1LA_0RF1LG_0RA0LB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RB_0RD1RB_1LE1RA_0LF1RG_0LA0RB_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_11534_07 : ~halts (TM_from_str "1RB1RE_0LC1LB_1LF0RD_0RE0LC_1RC1RG_0LA0LB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11534_08 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD0LB_1RA---_0RG0RF_1LD0RA_1RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 1%nat B A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11534_09 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD0LD_1RA1LC_0RG0RF_---0RG_1RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11534_10 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD0LD_1RA1LC_1RG0RF_---0RG_1RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1000 d1a=- *)
Lemma sbc7_11534_11 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD1LA_0RA0LE_0RG0LF_1LB0RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RB_1LD1RA_0LA0RE_0LG0RF_1RB0LC_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11534_12 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD1LA_0RA1LE_0RG0LF_1LB0RC_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RB_1LD1RA_0LA1RE_0LG0RF_1RB0LC_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11534_13 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD1LA_0RA1LE_0RG0LF_1LB0RC_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RB_1LD1RA_0LA1RE_0LG0RF_1RB0LC_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11534_14 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD1LA_0RA1LE_1RG0LF_1LB0RC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RB_1LD1RA_0LA1RE_1LG0RF_1RB0LC_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
