(* SBC7_9010.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9010) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_9010_00 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD0RA_1LE---_0LG0LF_1LE0LC_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD0LA_1RE---_0RG0RF_1RE0RC_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_9010_01 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD0RA_1LE---_0LG0LF_1LE1RE_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD0LA_1RE---_0RG0RF_1RE1LE_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_9010_02 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD0RA_1LE0LG_0LF0LD_1RB0LC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD0LA_1RE0RG_0RF0RD_1LB0RC_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_9010_03 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD0RA_1LE0LG_0LF0LD_1RB0LC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD0LA_1RE0RG_0RF0RD_1LB0RC_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_9010_04 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD0RA_1LE1LG_0LF0LD_1RB0LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD0LA_1RE1RG_0RF0RD_1LB0RC_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_9010_05 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD0RA_1LE1RG_0LF0LD_1RB0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD0LA_1RE1LG_0RF0RD_1LB0RC_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_9010_06 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD0RA_1LE1RG_0LF0LD_1RB0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD0LA_1RE1LG_0RF0RD_1LB0RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_9010_07 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD0RD_0LA0LG_1LF0RC_0LA0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD0LD_0RA0RG_1RF0LC_0RA0RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9010_08 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD0RD_0LA0RA_0LF0LG_1LC0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD0LD_0RA0LA_0RF0RG_1RC0RD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9010_09 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD0RD_0LA0RA_0LF0RA_1LC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD0LD_0RA0LA_0RF0LA_1RC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9010_10 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD0RD_0LA0RA_0LF0RG_1LC0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD0LD_0RA0LA_0RF0LG_1RC0RD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9010_11 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD0RD_0LA0RA_0LF0RG_1LC0LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD0LD_0RA0LA_0RF0LG_1RC0RD_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9010_12 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD0RD_0LA0RA_0LF0RG_1LC0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD0LD_0RA0LA_0RF0LG_1RC0RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9010_13 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD0RD_0LA0RA_0LF1LG_1LC0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD0LD_0RA0LA_0RF1RG_1RC0RD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9010_14 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD0RD_0LA0RA_0LF1LG_1LC0LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD0LD_0RA0LA_0RF1RG_1RC0RD_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
