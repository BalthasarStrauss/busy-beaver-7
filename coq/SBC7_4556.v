(* SBC7_4556.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4556) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4556_00 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0LD_1LE0RB_1LF0LE_0LB0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RB_1LD0RD_1RE0LB_1RF0RE_0RB0RA_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4556_01 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD1RE_1RE1RF_0LD0RC_1LA---_0RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4556_02 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD1RE_1RE1RF_0LD0RC_1LA---_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4556_03 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD1RF_0LE0LG_---1LC_1RC0RC_1LE1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1110 d1a=- *)
Lemma sbc7_4556_04 : ~halts (TM_from_str "1RB0LG_1RC1LC_1LD0LA_0LF0RE_0RC1RE_0LA1LB_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1110 d1a=- *)
Lemma sbc7_4556_05 : ~halts (TM_from_str "1RB0LG_1RC1LC_1LD0LA_0LF0RE_0RC1RE_1LE1LB_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_4556_06 : ~halts (TM_from_str "1RB0LG_1RC1LD_0LD---_1LE0LD_0RF0LB_1RG1RF_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4556_07 : ~halts (TM_from_str "1RB0LG_1RC1LD_0LD---_1LF1RE_0RD0LG_0LB0RA_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0RD---_1RF1LE_0LD0RG_0RB0LA_0RF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4556_08 : ~halts (TM_from_str "1RB0LG_1RC1LD_0LD---_1LF1RE_0RD1LA_0LB1RA_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0RD---_1RF1LE_0LD1RA_0RB1LA_0LE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_4556_09 : ~halts (TM_from_str "1RB0LG_1RC1LD_0LD0RF_1RF1LE_1RC0LF_1LA0RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0RD0LF_1LF1RE_1LC0RF_1RA0LB_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_4556_10 : ~halts (TM_from_str "1RB0LG_1RC1LD_0LD0RF_1RF1LE_1RC0LF_1LA0RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0RD0LF_1LF1RE_1LC0RF_1RA0LB_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4556_11 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD---_1LE0RE_0LB1RF_0RD0LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD---_1RE0LE_0RB1LF_0LD0RA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4556_12 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD---_1LE0RF_0LB0RA_0LB0RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD---_1RE0LF_0RB0LA_0RB0LE_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4556_13 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD---_1LE0RF_0LB0RA_0LB0RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD---_1RE0LF_0RB0LA_0RB0LF_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4556_14 : ~halts (TM_from_str "1RB0LG_1RC1LD_0RD---_1LE0RF_0LB0RA_0LB1LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_0LD---_1RE0LF_0RB0LA_0RB1RC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
