(* SBC7_6090.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6090) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6090_00 : ~halts (TM_from_str "1RB0RE_1RC1RE_1LD---_1RF0LE_0RF0RC_0LC0RG_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6090_01 : ~halts (TM_from_str "1RB0RE_1RC1RE_1LD---_1RF0LE_0RF0RC_0LC0RG_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6090_02 : ~halts (TM_from_str "1RB0RE_1RC1RE_1LD0RA_1LE0LD_0LF0LG_1LA0LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LE_1RD0LA_1RE0RD_0RF0RG_1RA0RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6090_03 : ~halts (TM_from_str "1RB0RE_1RC1RE_1LD0RA_1LE0LD_0LF0LG_1RB0LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LE_1RD0LA_1RE0RD_0RF0RG_1LB0RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_6090_04 : ~halts (TM_from_str "1RB0RE_1RC1RE_1LD0RA_1LE0LD_0LF0LG_1RB1LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LE_1RD0LA_1RE0RD_0RF0RG_1LB1RC_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_6090_05 : ~halts (TM_from_str "1RB0RE_1RC1RE_1LD0RA_1RB0LA_0LF---_1LG0RB_0RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6090_06 : ~halts (TM_from_str "1RB0RE_1RC1RE_1LD0RB_1LE1LC_0LA0LF_0LG0RB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LE_1RD0LB_1RE1RC_0RA0RF_0RG0LB_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_6090_07 : ~halts (TM_from_str "1RB0RE_1RC1RF_0LC0LD_1LE1RD_0LF0LD_0RA0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6090_08 : ~halts (TM_from_str "1RB0RE_1RC1RF_0LD---_0LE1LD_1RA1RF_0RG0RA_0RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6090_09 : ~halts (TM_from_str "1RB0RE_1RC1RF_0LD---_0LE1LD_1RA1RF_0RG0RA_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6090_10 : ~halts (TM_from_str "1RB0RE_1RC1RF_0LD---_0LE1LD_1RA1RF_0RG0RA_1RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6090_11 : ~halts (TM_from_str "1RB0RE_1RC1RF_0LD---_0LE1LD_1RA1RF_1RG0RA_0LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6090_12 : ~halts (TM_from_str "1RB0RE_1RC1RF_0LD---_0LE1LD_1RA1RF_1RG0RA_0LF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6090_13 : ~halts (TM_from_str "1RB0RE_1RC1RF_0LD---_0LE1LD_1RE1RF_0RG0RA_0LB0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6090_14 : ~halts (TM_from_str "1RB0RE_1RC1RF_0LD---_0LE1LD_1RE1RF_0RG0RA_0LB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
