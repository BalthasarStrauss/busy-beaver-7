(* SBC7_6082.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6082) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6082_00 : ~halts (TM_from_str "1RB0RE_1RC1LF_1LD---_1RF0LE_0RF0RC_1LA0RG_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6082_01 : ~halts (TM_from_str "1RB0RE_1RC1LF_1LD---_1RF0LE_0RF1RA_0LC0RG_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6082_02 : ~halts (TM_from_str "1RB0RE_1RC1LF_1LD---_1RF0LE_0RF1RA_0LC0RG_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6082_03 : ~halts (TM_from_str "1RB0RE_1RC1LF_1LD---_1RF0LE_0RF1RA_1LA0RG_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6082_04 : ~halts (TM_from_str "1RB0RE_1RC1LF_1LD---_1RF1LA_0RF1LD_0LC0RG_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6082_05 : ~halts (TM_from_str "1RB0RE_1RC1LF_1LD---_1RF1LA_0RF1LD_0LC0RG_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6082_06 : ~halts (TM_from_str "1RB0RE_1RC1LF_1LD---_1RF1LA_0RF1LD_1LA0RG_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6082_07 : ~halts (TM_from_str "1RB0RE_1RC1LF_1LD---_1RG0LE_0RG1RA_1LA0RD_0LC1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6082_08 : ~halts (TM_from_str "1RB0RE_1RC1LF_1LD---_1RG0LE_0RG1RA_1RA0RD_0LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6082_09 : ~halts (TM_from_str "1RB0RE_1RC1LF_1LD---_1RG1RE_1LD0LB_0LD1LF_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6082_10 : ~halts (TM_from_str "1RB0RE_1RC1LF_1LD0RA_1LE0LD_0LA0LB_0LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RF_1RD0LA_1RE0RD_0RA0RB_0RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_6082_11 : ~halts (TM_from_str "1RB0RE_1RC1LF_1LD0RA_1LE1LD_0LA1RB_---0LG_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RF_1RD0LA_1RE1RD_0RA1LB_---0RG_1RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6082_12 : ~halts (TM_from_str "1RB0RE_1RC1LF_1LD1LG_1LE0LD_1RB1LG_---0LA_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RF_1RD1RG_1RE0RD_1LB1RG_---0RA_0RF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6082_13 : ~halts (TM_from_str "1RB0RE_1RC1LF_1LD1RG_1LE0LD_1RB0LF_---0LA_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RF_1RD1LG_1RE0RD_1LB0RF_---0RA_0RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6082_14 : ~halts (TM_from_str "1RB0RE_1RC1LF_1RD---_0LA1RE_1LA0RG_1RG0LF_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
