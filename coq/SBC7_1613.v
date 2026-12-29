(* SBC7_1613.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1613) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1613_00 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_0RA0LG_1RF1RE_0RA0RD_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1613_01 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_0RA0LG_1RF1RE_0RB0RD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1613_02 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_0RA0RA_1RF1RE_0RG0RD_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1613_03 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_0RA0RA_1RF1RE_0RG0RD_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1613_04 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_0RA0RA_1RF1RE_0RG0RD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1613_05 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_0RA0RA_1RF1RE_0RG0RD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1613_06 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_0RA0RG_1RF1RE_0RB0RD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1613_07 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_1LA---_1RB0RF_1RG1LG_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA1RD_1RA---_1LB0LF_1LG1RG_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1613_08 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_1LA---_1RB0RF_1RG1LG_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA1RD_1RA---_1LB0LF_1LG1RG_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1613_09 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_1LA0LG_1RB0RF_0LD1LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA1RD_1RA0RG_1LB0LF_0RD1RF_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1613_10 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_1LA1LG_1RB0RF_0LC1LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA1RD_1RA1RG_1LB0LF_0RC1RF_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1613_11 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_1LA1LG_1RB0RF_0LD1LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA1RD_1RA1RG_1LB0LF_0RD1RF_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1613_12 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_1LA1RG_1RB1LF_1RE0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RA1RD_1RA1LG_1LB1RF_1LE0RD_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1613_13 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_1RC0RA_1RF1RE_0RG0RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1613_14 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_1RC0RA_1RF1RE_0RG0RD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.
