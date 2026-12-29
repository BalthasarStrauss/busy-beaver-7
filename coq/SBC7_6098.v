(* SBC7_6098.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6098) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_6098_00 : ~halts (TM_from_str "1RB0RE_1RC1RG_1LD1RE_1LB0LC_1LF0RA_0RA0LC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_6098_01 : ~halts (TM_from_str "1RB0RE_1RC1RG_1LD1RG_0LF0RA_1RD0LD_1LE1RF_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100110 d1=100100 d1a=- *)
Lemma sbc7_6098_02 : ~halts (TM_from_str "1RB0RE_1RC1RG_1RD---_1LA0RA_0LD0LF_1LE0RF_1RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LG_1LD---_1RA0LA_0RD0RF_1RE0LF_1LE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_6098_03 : ~halts (TM_from_str "1RB0RE_1RC1RG_1RD0LF_1LE---_0LD0LF_1RA1LF_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A E (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_6098_04 : ~halts (TM_from_str "1RB0RE_1RC1RG_1RD1LA_1RE0LF_1LD0RA_1LD0LF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6098_05 : ~halts (TM_from_str "1RB0RE_1RC1RG_1RD1RD_1RE0LF_1LD0RA_1LD0LF_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6098_06 : ~halts (TM_from_str "1RB0RE_1RC1RG_1RD1RE_1RE0LF_1LD0RA_1LD0LF_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6098_07 : ~halts (TM_from_str "1RB0RE_1RC1RG_1RD1RF_1RE0LF_1LD0RA_1LD0LF_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6098_08 : ~halts (TM_from_str "1RB0RF_0LB0LC_0LD0LG_1RE1LF_0RF1LA_1LC1RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB0RC_0RD0RG_1LE1RF_0LF1RA_1RC1LE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6098_09 : ~halts (TM_from_str "1RB0RF_0LB0LC_0LD1RG_1RE1LF_0RF1LA_1LC1RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB0RC_0RD1LG_1LE1RF_0LF1RA_1RC1LE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_6098_10 : ~halts (TM_from_str "1RB0RF_0LB0LC_1LD0RD_0RE0LF_1RC1LE_1LG---_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB0RC_1RD0LD_0LE0RF_1LC1RE_1RG---_0RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6098_11 : ~halts (TM_from_str "1RB0RF_0LB0LC_1LD1RE_0LE---_1RF0LG_0RC1LG_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6098_12 : ~halts (TM_from_str "1RB0RF_0LB0LC_1RD0RG_0RE1LA_1LF1RC_0LC0RD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_6098_13 : ~halts (TM_from_str "1RB0RF_0LB0LC_1RD1LD_0LE1RB_0RF1LC_1RG---_0RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6098_14 : ~halts (TM_from_str "1RB0RF_0LB0RC_1LD0RE_1LA1RF_1LA0RD_---0LG_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB0LC_1RD0LE_1RA1LF_1RA0LD_---0RG_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
