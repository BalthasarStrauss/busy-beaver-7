(* SBC7_11543.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11543) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11543_00 : ~halts (TM_from_str "1RB1RE_0LC1LE_1RD1LB_0RA0LG_0RF---_1RC0RD_0LG1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11543_01 : ~halts (TM_from_str "1RB1RE_0LC1LE_1RD1LB_0RA0LG_0RF---_1RC0RD_0LG1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11543_02 : ~halts (TM_from_str "1RB1RE_0LC1LE_1RD1LB_0RA0LG_0RF---_1RC0RD_1LC0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11543_03 : ~halts (TM_from_str "1RB1RE_0LC1LE_1RD1LB_0RA0LG_1LA0RF_1RC0RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11543_04 : ~halts (TM_from_str "1RB1RE_0LC1LE_1RD1LB_0RA0RG_0RF---_1RC0RD_0LG0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11543_05 : ~halts (TM_from_str "1RB1RE_0LC1LE_1RD1LB_0RA0RG_0RF---_1RC0RD_0LG1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11543_06 : ~halts (TM_from_str "1RB1RE_0LC1LE_1RD1LB_0RA0RG_0RF---_1RC0RD_0LG1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11543_07 : ~halts (TM_from_str "1RB1RE_0LC1LE_1RE1LD_0LE0RA_0RF0LG_1LG0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RE_1LE1RD_0RE0LA_0LF0RG_1RG0LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11543_08 : ~halts (TM_from_str "1RB1RE_0LC1LE_1RF1LD_1LA0LB_0RC0RD_0RG0RF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11543_09 : ~halts (TM_from_str "1RB1RE_0LC1LE_1RF1LD_1LA0LB_0RC0RD_0RG0RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11543_10 : ~halts (TM_from_str "1RB1RE_0LC1LF_0LA1RD_0RE0LF_1LC1RA_---0RG_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11543_11 : ~halts (TM_from_str "1RB1RE_0LC1LF_0LE1LD_1LC0RG_1RF1RD_1RA0RA_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=25000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11543_12 : ~halts (TM_from_str "1RB1RE_0LC1LF_1LD1LC_0RA1LF_0RA0LD_0LE0LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RF_1RD1RC_0LA1RF_0LA0RD_0RE0RG_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 25000%N 3%nat A E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 20000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11543_13 : ~halts (TM_from_str "1RB1RE_0LC1LF_1RC1LD_1LB0RA_0RA1RB_0LC0LG_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RF_1LC1RD_1RB0LA_0LA1LB_0RC0RG_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_11543_14 : ~halts (TM_from_str "1RB1RE_0LC1LF_1RC1LD_1LB0RA_0RA1RF_0LC1LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RF_1LC1RD_1RB0LA_0LA1LF_0RC1RG_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
