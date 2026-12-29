(* SBC7_3576.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3576) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3576_00 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA1LD_0LB0LG_1RF0LD_0RA0LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA1RD_0RB0RG_1LF0RD_0LA0RC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3576_01 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA1LD_0LB0LG_1RF0LD_0RA0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA1RD_0RB0RG_1LF0RD_0LA0RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3576_02 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA1LD_0LB0LG_1RF0LD_0RA0LC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA1RD_0RB0RG_1LF0RD_0LA0RC_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3576_03 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA1LD_0LB0LG_1RF0LD_0RA0LC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA1RD_0RB0RG_1LF0RD_0LA0RC_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3576_04 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA1LD_0LB0RD_1RF0LA_0RG0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA1RD_0RB0LD_1LF0RA_0LG0RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3576_05 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA1LD_0LB0RD_1RF0LG_0RG0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA1RD_0RB0LD_1LF0RG_0LG0RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3576_06 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA1LD_0LB1LG_1RF0LD_0RA0LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA1RD_0RB1RG_1LF0RD_0LA0RC_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3576_07 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA1LD_0LB1RB_1RF0LD_0RG0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA1RD_0RB1LB_1LF0RD_0LG0RC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_3576_08 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA1LD_1LA---_0LC0RF_0LA0RG_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA1RD_1RA---_0RC0LF_0RA0LG_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_3576_09 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA1LD_1LA---_0LC0RF_0LA0RG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA1RD_1RA---_0RC0LF_0RA0LG_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_3576_10 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA1LD_1LA---_0LC0RF_0LA0RG_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA1RD_1RA---_0RC0LF_0RA0LG_0RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_3576_11 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA1LD_1LA0LD_1LD1RF_0LF0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA1RD_1RA0RD_1RD1LF_0RF0LG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_3576_12 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA1LD_1LC---_1LF1RG_1LA0LF_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA1RD_1RC---_1RF1LG_1RA0RF_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3576_13 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA1LD_1RA0LG_0LC1LF_1RB1LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA1RD_1LA0RG_0RC1RF_1LB1RC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3576_14 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RB0LD_1LA0RB_1RB1LF_0LG---_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_0LB0RD_1RA0LB_1LB1RF_0RG---_1LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
