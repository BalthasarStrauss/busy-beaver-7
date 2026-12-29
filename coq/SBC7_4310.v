(* SBC7_4310.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4310) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_4310_00 : ~halts (TM_from_str "1RB0LG_0LC1RD_---1RD_0RE0RC_1LF1RA_0LG1LB_1RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_4310_01 : ~halts (TM_from_str "1RB0LG_0LC1RD_---1RD_0RE0RC_1LF1RA_0LG1LB_1RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_4310_02 : ~halts (TM_from_str "1RB0LG_0LC1RD_---1RD_0RE0RC_1LF1RA_0LG1LB_1RG1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4310_03 : ~halts (TM_from_str "1RB0LG_0LC1RD_0LF1RD_0RE0RG_1LF0RC_0RA1LE_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4310_04 : ~halts (TM_from_str "1RB0LG_0LC1RD_0RD1LB_1LE0LF_1RC0RG_---1LA_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4310_05 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LA0LD_1LE0RF_0RD0RG_0LB---_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4310_06 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LA0LD_1LE1RF_0RD0RG_0LA---_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_4310_07 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LA0RC_1RE---_1LF0RF_0RB0LA_1RF1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4310_08 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LA0RD_1LE0RF_0RD0RG_0LB---_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4310_09 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LA0RD_1LE1RF_0RD0RG_0LA---_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_4310_10 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LA1LD_0RE1LE_1LF1RA_0LC0LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LD_1RA1RD_0LE1RE_1RF1LA_0RC0RF_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4310_11 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LD0RD_0LE0RF_1RF1LA_0RC---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LD_1RD0LD_0RE0LF_1LF1RA_0LC---_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_4310_12 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LD0RD_0RE0RF_1LB1RA_---1LC_0LC1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_4310_13 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LD0RD_0RE0RF_1LB1RA_---1LG_1LD1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_4310_14 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LD0RD_0RE1RF_1LB1RA_---1LA_0RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
