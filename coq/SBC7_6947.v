(* SBC7_6947.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6947) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6947_00 : ~halts (TM_from_str "1RB1LA_0LC0RA_0LE1RD_1LE0LC_0RA0LF_1LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LA_0RE1LD_1RE0RC_0LA0RF_1RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6947_01 : ~halts (TM_from_str "1RB1LA_0LC0RA_0LE1RD_1LE0LC_0RA0LF_1LD1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LA_0RE1LD_1RE0RC_0LA0RF_1RD1RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6947_02 : ~halts (TM_from_str "1RB1LA_0LC0RA_0LE1RD_1LE0LC_0RG0LF_1LD0RA_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LA_0RE1LD_1RE0RC_0LG0RF_1RD0LA_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6947_03 : ~halts (TM_from_str "1RB1LA_0LC0RA_0LE1RD_1LE0LC_1LG0LF_1LD0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LA_0RE1LD_1RE0RC_1RG0RF_1RD0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6947_04 : ~halts (TM_from_str "1RB1LA_0LC0RA_0LE1RD_1LE0LC_1LG0LF_1LD0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LA_0RE1LD_1RE0RC_1RG0RF_1RD0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6947_05 : ~halts (TM_from_str "1RB1LA_0LC0RA_0LE1RD_1LE0LC_1LG0LF_1LD0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LA_0RE1LD_1RE0RC_1RG0RF_1RD0LA_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6947_06 : ~halts (TM_from_str "1RB1LA_0LC0RA_0LE1RD_1LE0LC_1LG0LF_1LD0RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LA_0RE1LD_1RE0RC_1RG0RF_1RD0LA_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6947_07 : ~halts (TM_from_str "1RB1LA_0LC0RA_0LE1RD_1LE0LC_1LG0LF_1LD0RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LA_0RE1LD_1RE0RC_1RG0RF_1RD0LC_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6947_08 : ~halts (TM_from_str "1RB1LA_0LC0RA_0LE1RD_1LE0LC_1LG0LF_1LD0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LA_0RE1LD_1RE0RC_1RG0RF_1RD0LG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_6947_09 : ~halts (TM_from_str "1RB1LA_0LC0RA_0LE1RD_1LE0LC_1LG0LF_1LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LA_0RE1LD_1RE0RC_1RG0RF_1RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6947_10 : ~halts (TM_from_str "1RB1LA_0LC0RA_0LE1RD_1LE0LC_1RB0LF_1LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LA_0RE1LD_1RE0RC_1LB0RF_1RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6947_11 : ~halts (TM_from_str "1RB1LA_0LC0RA_0LE1RD_1LE0LC_1RG0LF_1LD0RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LA_0RE1LD_1RE0RC_1LG0RF_1RD0LA_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6947_12 : ~halts (TM_from_str "1RB1LA_0LC0RA_0LE1RD_1LE0LC_1RG0LF_1LD0RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LA_0RE1LD_1RE0RC_1LG0RF_1RD0LA_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6947_13 : ~halts (TM_from_str "1RB1LA_0LC0RA_0LE1RD_1LE0LC_1RG0LF_1LD0RA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LA_0RE1LD_1RE0RC_1LG0RF_1RD0LA_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6947_14 : ~halts (TM_from_str "1RB1LA_0LC0RA_0LE1RD_1LE0RG_1RG0LF_1LD0RA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LA_0RE1LD_1RE0LG_1LG0RF_1RD0LA_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
