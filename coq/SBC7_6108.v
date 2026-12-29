(* SBC7_6108.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6108) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6108_00 : ~halts (TM_from_str "1RB0RF_0LC0LC_0LD1LC_1RE1RA_1RD---_0RG0RD_1LE1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6108_01 : ~halts (TM_from_str "1RB0RF_0LC0LC_0LD1LC_1RE1RA_1RD---_0RG0RD_1LF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6108_02 : ~halts (TM_from_str "1RB0RF_0LC0LC_0LD1LC_1RE1RA_1RD---_1RG0RD_1LB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6108_03 : ~halts (TM_from_str "1RB0RF_0LC0LC_0LD1LC_1RE1RA_1RD---_1RG0RD_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6108_04 : ~halts (TM_from_str "1RB0RF_0LC0LC_0LD1LC_1RE1RA_1RD---_1RG0RD_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6108_05 : ~halts (TM_from_str "1RB0RF_0LC0LC_0LD1LC_1RE1RA_1RD---_1RG0RD_1RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_6108_06 : ~halts (TM_from_str "1RB0RF_0LC0LC_0LE0RD_1LB---_1LF0RF_0RG0LD_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RC_0RE0LD_1RB---_1RF0LF_0LG0RD_1LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_6108_07 : ~halts (TM_from_str "1RB0RF_0LC0LC_0LE0RD_1LB---_1LF1LF_0RG0LD_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RC_0RE0LD_1RB---_1RF1RF_0LG0RD_1LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_6108_08 : ~halts (TM_from_str "1RB0RF_0LC0LC_0LE0RD_1LB---_1LF1LG_0RG0LD_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RC_0RE0LD_1RB---_1RF1RG_0LG0RD_1LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_6108_09 : ~halts (TM_from_str "1RB0RF_0LC0LC_0LE0RD_1LB---_1LF1LG_0RG0LD_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RC_0RE0LD_1RB---_1RF1RG_0LG0RD_1LA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_6108_10 : ~halts (TM_from_str "1RB0RF_0LC0LC_0LE1RD_1LB---_1LF0RC_0RG0LD_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RC_0RE1LD_1RB---_1RF0LC_0LG0RD_1LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_6108_11 : ~halts (TM_from_str "1RB0RF_0LC0LC_0LE1RD_1LB---_1LF0RF_0RG0LD_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RC_0RE1LD_1RB---_1RF0LF_0LG0RD_1LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_6108_12 : ~halts (TM_from_str "1RB0RF_0LC0LC_0LE1RD_1LB---_1LF1LF_0RG0LD_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RC_0RE1LD_1RB---_1RF1RF_0LG0RD_1LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_6108_13 : ~halts (TM_from_str "1RB0RF_0LC0LC_0LE1RD_1LB---_1LF1LG_0RG0LD_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RC_0RE1LD_1RB---_1RF1RG_0LG0RD_1LA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_6108_14 : ~halts (TM_from_str "1RB0RF_0LC0LC_0LE1RD_1LB---_1RC1LF_0RG0LD_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RC_0RE1LD_1RB---_1LC1RF_0LG0RD_1LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
