(* SBC7_5888.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5888) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5888_00 : ~halts (TM_from_str "1RB0RE_0RC1RF_1LD0RA_0LE0LF_1RB1LA_0LD1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LF_1RD0LA_0RE0RF_1LB1RA_0RD1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5888_01 : ~halts (TM_from_str "1RB0RE_0RC1RF_1LD0RA_0LE0LG_1RB0LF_1LC1LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LF_1RD0LA_0RE0RG_1LB0RF_1RC1RC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_5888_02 : ~halts (TM_from_str "1RB0RE_0RC1RF_1LD0RG_1LA1LF_0LA0LC_1RA0RE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5888_03 : ~halts (TM_from_str "1RB0RE_0RC1RF_1LD1RA_0LA0RG_0LC---_0LF0LD_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5888_04 : ~halts (TM_from_str "1RB0RE_0RC1RF_1LD1RA_0LA0RG_0LC0LD_0LE---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5888_05 : ~halts (TM_from_str "1RB0RE_0RC1RF_1LD1RA_0LE1LC_0LF0LD_1LB0LG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LF_1RD1LA_0RE1RC_0RF0RD_1RB0RG_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_5888_06 : ~halts (TM_from_str "1RB0RE_0RC1RF_1LD1RB_0LE0LG_1RB1LC_0LF0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LF_1RD1LB_0RE0RG_1LB1RC_0RF0RA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5888_07 : ~halts (TM_from_str "1RB0RE_0RC1RG_0LD0RE_1RE1LC_0RF0LF_1LC1RB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5888_08 : ~halts (TM_from_str "1RB0RE_0RC1RG_0LD1LA_1LE1RD_1RF0LF_0LD0RA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5888_09 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LB0LD_1LE---_1RA1RF_0RA1LG_1LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_5888_10 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD0LE_1RE0RD_1RF1LC_1RA0LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LG_1RD0RE_1LE0LD_1LF1RC_1LA0RC_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [0;1;0;0] [1;1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_5888_11 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD0LF_0LE0LD_1RB1LC_0RA---_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LG_1RD0RF_0RE0RD_1LB1RC_0LA---_0RG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5888_12 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD0LF_0LE0LD_1RB1LC_0RE---_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LG_1RD0RF_0RE0RD_1LB1RC_0LE---_0RG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5888_13 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD0RF_1RA0RF_1LC1RB_0RE0LE_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5888_14 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD0RF_1RA0RF_1LC1RB_0RE0LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
