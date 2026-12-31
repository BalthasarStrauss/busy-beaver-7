(* SBC7_12240.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12240) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12240_00 : ~halts (TM_from_str "1RB1RG_0LC1RE_0LD1LC_1RA1RB_0RD0RF_0LE0RB_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12240_01 : ~halts (TM_from_str "1RB1RG_0LC1RE_0LD1LC_1RA1RB_0RD0RF_1RA0RB_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12240_02 : ~halts (TM_from_str "1RB1RG_0LC1RE_0LD1LC_1RA1RB_0RD0RF_1RA0RB_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12240_03 : ~halts (TM_from_str "1RB1RG_0LC1RE_0LD1LC_1RA1RB_0RD0RF_1RA0RB_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12240_04 : ~halts (TM_from_str "1RB1RG_0LC1RE_0LD1LC_1RA1RB_0RD1RF_---0RG_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=1000 d1=1100 d1a=- *)
Lemma sbc7_12240_05 : ~halts (TM_from_str "1RB1RG_0LC1RE_1LD0LD_0LE0LC_1LF0RF_1RA1LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LE_1RD0RD_0RE0RC_1RF0LF_1LA1RD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0] [1;1;0;0] [1;1;0;1] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=1000 d1=1100 d1a=- *)
Lemma sbc7_12240_06 : ~halts (TM_from_str "1RB1RG_0LC1RE_1LD0LD_0LE0LC_1LF0RF_1RA1LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LE_1RD0RD_0RE0RC_1RF0LF_1LA1RD_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0] [1;1;0;0] [1;1;0;1] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_12240_07 : ~halts (TM_from_str "1RB1RG_0LC1RE_1LD0RB_1RB1LB_0RF0LE_1RC1RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_12240_08 : ~halts (TM_from_str "1RB1RG_0LC1RE_1LD1RC_1RD0LB_0RF0RF_0RA0LB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_12240_09 : ~halts (TM_from_str "1RB1RG_0LC1RE_1LD1RC_1RD0LB_0RF0RF_0RA0LC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_12240_10 : ~halts (TM_from_str "1RB1RG_0LC1RE_1LD1RC_1RD0LB_0RF0RG_0RA0LC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_12240_11 : ~halts (TM_from_str "1RB1RG_0LC1RE_1LD1RC_1RD0LB_1LB0RF_0RA0LB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_12240_12 : ~halts (TM_from_str "1RB1RG_0LC1RE_1LD1RC_1RE0LB_0RF0RF_0RA0LC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_12240_13 : ~halts (TM_from_str "1RB1RG_0LC1RE_1LD1RC_1RE0LB_1LB0RF_0RA0LB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_12240_14 : ~halts (TM_from_str "1RB1RG_0LC1RE_1LD1RC_1RE0LB_1LB0RF_0RA0LC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.
