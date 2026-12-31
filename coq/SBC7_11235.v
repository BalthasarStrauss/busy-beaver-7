(* SBC7_11235.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11235) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11235_00 : ~halts (TM_from_str "1RB1RD_0LC1LD_1RE1LA_0RG0LC_0RF---_1LB1RD_0LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11235_01 : ~halts (TM_from_str "1RB1RD_0LC1LD_1RE1LA_0RG0LC_0RF---_1LG1RD_0LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11235_02 : ~halts (TM_from_str "1RB1RD_0LC1LD_1RE1LA_1RF0LC_0RA---_1RC0LG_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11235_03 : ~halts (TM_from_str "1RB1RD_0LC1LD_1RE1LA_1RF0LC_0RA0RG_1RC1LE_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11235_04 : ~halts (TM_from_str "1RB1RD_0LC1LD_1RF1LA_1LC0RE_0RF0LD_1LA0RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_11235_05 : ~halts (TM_from_str "1RB1RD_0LC1LE_0LF0LD_0RE0RG_1LB0RA_1RF1RD_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_11235_06 : ~halts (TM_from_str "1RB1RD_0LC1LE_1LD1LB_1RE0RF_0RA0RA_1LB0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_11235_07 : ~halts (TM_from_str "1RB1RD_0LC1LE_1LD1LB_1RE0RF_0RA0RA_1LB0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_11235_08 : ~halts (TM_from_str "1RB1RD_0LC1LE_1LD1LB_1RE0RF_0RA0RA_1LB1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_11235_09 : ~halts (TM_from_str "1RB1RD_0LC1LE_1LD1LB_1RE0RF_0RA0RA_1LB1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_11235_10 : ~halts (TM_from_str "1RB1RD_0LC1LE_1LD1LB_1RE0RF_0RA0RA_1LB1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11235_11 : ~halts (TM_from_str "1RB1RD_0LC1LE_1RA1RD_1LB0RA_1LF0RA_1LD1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC1RE_1LA1LD_1RB0LA_1RF0LA_1RD1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11235_12 : ~halts (TM_from_str "1RB1RD_0LC1LE_1RA1RD_1LB0RA_1LF0RC_1LD1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC1RE_1LA1LD_1RB0LA_1RF0LC_1RD1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11235_13 : ~halts (TM_from_str "1RB1RD_0LC1LF_0RD0RB_1LE0RA_1RE1LB_0LE1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC1RF_0LD0LB_1RE0LA_1LE1RB_0RE1RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11235_14 : ~halts (TM_from_str "1RB1RD_0LC1LF_0RD0RD_1LE0RA_1RE1LB_0LE1LG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC1RF_0LD0LD_1RE0LA_1LE1RB_0RE1RG_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
