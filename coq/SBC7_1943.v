(* SBC7_1943.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1943) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_1943_00 : ~halts (TM_from_str "1RB0LC_0RC1LG_1LD0RD_0RE0RA_0LA1LF_0RB---_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RG_1RD0LD_0LE0LA_0RA1RF_0LB---_1RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_1943_01 : ~halts (TM_from_str "1RB0LC_0RC1LG_1LD0RD_0RE0RA_0LA1LF_0RB---_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RG_1RD0LD_0LE0LA_0RA1RF_0LB---_1RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_1943_02 : ~halts (TM_from_str "1RB0LC_0RC1LG_1LD0RF_1LE---_0LA0LB_1RE0RA_1RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RG_1RD0LF_1RE---_0RA0RB_1LE0LA_1LC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001101 d1a=- *)
Lemma sbc7_1943_03 : ~halts (TM_from_str "1RB0LC_0RC1LG_1LD0RF_1LE---_0LA0LD_0RA1RG_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RG_1RD0LF_1RE---_0RA0RD_0LA1LG_1LA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_1943_04 : ~halts (TM_from_str "1RB0LC_0RC1LG_1LD0RF_1LE---_0LA1LD_0LC0RA_1RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RG_1RD0LF_1RE---_0RA1RD_0RC0LA_1LC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_1943_05 : ~halts (TM_from_str "1RB0LC_0RC1LG_1LD0RF_1LE---_0LA1LD_1RE0RA_1RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RG_1RD0LF_1RE---_0RA1RD_1LE0LA_1LC1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_1943_06 : ~halts (TM_from_str "1RB0LC_0RC1LG_1LD0RF_1LE1LF_0RD0LB_1RB0RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RG_1RD0LF_1RE1RF_0LD0RB_1LB0LA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1943_07 : ~halts (TM_from_str "1RB0LC_0RC1LG_1LD1RB_1LE1RF_1RB1RF_---0LB_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RG_1RD1LB_1RE1LF_1LB1LF_---0RB_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1943_08 : ~halts (TM_from_str "1RB0LC_0RC1LG_1LD1RE_0LE0RA_1RB0RF_0LC---_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1943_09 : ~halts (TM_from_str "1RB0LC_0RC1LG_1LD1RE_0LE0RA_1RB0RF_0LC---_0RG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1943_10 : ~halts (TM_from_str "1RB0LC_0RC1LG_1LD1RE_0LE0RA_1RB0RF_0LC0RB_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1943_11 : ~halts (TM_from_str "1RB0LC_0RC1LG_1LD1RE_0LE1RB_0RF1LD_0LA0RB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_1943_12 : ~halts (TM_from_str "1RB0LC_0RC1LG_1LD1RE_0RE---_1RA1LF_0LG0RA_0LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1943_13 : ~halts (TM_from_str "1RB0LC_0RC1LG_1LD1RE_0RE0RB_1RB1LF_0LE0RA_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_1943_14 : ~halts (TM_from_str "1RB0LC_0RC1LG_1LD1RF_0LE0LB_1RA1LF_0RA0RA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.
