(* SBC7_5769.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5769) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_5769_00 : ~halts (TM_from_str "1RB0RE_0LC1RE_1LE1LD_1LB1RA_0RD1LF_0RF0RG_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5769_01 : ~halts (TM_from_str "1RB0RE_0LC1RE_1RD1LB_0LB1LG_0RF0RD_1LB1RC_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5769_02 : ~halts (TM_from_str "1RB0RE_0LC1RE_1RD1LB_0RA0RF_1LC0LG_1RC0RD_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5769_03 : ~halts (TM_from_str "1RB0RE_0LC1RE_1RE1LD_0LE0RA_0RF0LG_1LG0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LE_1LE1RD_0RE0LA_0LF0RG_1RG0LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_5769_04 : ~halts (TM_from_str "1RB0RE_0LC1RF_---1RD_1LE1RD_0LF0LD_0RA0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_5769_05 : ~halts (TM_from_str "1RB0RE_0LC1RF_0LC1RD_1LE1RC_0LF0LD_0RA0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5769_06 : ~halts (TM_from_str "1RB0RE_0LC1RF_0LD1RC_1RE0RE_1LB0RG_0LE0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=001100 d1a=- *)
Lemma sbc7_5769_07 : ~halts (TM_from_str "1RB0RE_0LC1RF_0LD1RD_1LE---_1RA0LF_1LB1LG_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;1;0;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_5769_08 : ~halts (TM_from_str "1RB0RE_0LC1RF_0RA1LD_0LE0RB_1LB---_0RD1LG_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_5769_09 : ~halts (TM_from_str "1RB0RE_0LC1RF_0RA1LD_0LE0RB_1LB1LG_0RD1RD_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_5769_10 : ~halts (TM_from_str "1RB0RE_0LC1RF_0RA1RD_1LE0LC_0LF0LD_0RA0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5769_11 : ~halts (TM_from_str "1RB0RE_0LC1RF_0RG0LD_0LE---_1RF1LB_0RB0LA_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LF_0LG0RD_0RE---_1LF1RB_0LB0RA_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5769_12 : ~halts (TM_from_str "1RB0RE_0LC1RF_0RG0LD_0LE---_1RF1LB_0RG0LA_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LF_0LG0RD_0RE---_1LF1RB_0LG0RA_1RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5769_13 : ~halts (TM_from_str "1RB0RE_0LC1RF_0RG0LD_0LE---_1RF1LB_0RG0LA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LF_0LG0RD_0RE---_1LF1RB_0LG0RA_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5769_14 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1RC_1RA0LB_0LF---_0RG0LB_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
