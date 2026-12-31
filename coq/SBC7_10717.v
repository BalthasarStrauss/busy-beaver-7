(* SBC7_10717.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10717) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10717_00 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD1RC_0LF1LE_1LD0LD_1LG0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD1LC_0RF1RE_1RD0RD_1RG0LG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10717_01 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD1RC_0LF1LE_1LD0LD_1LG1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD1LC_0RF1RE_1RD0RD_1RG1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10717_02 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD1RC_0LF1LE_1LD0LD_1RD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD1LC_0RF1RE_1RD0RD_1LD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10717_03 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD1RC_1LF1LE_1LD0LD_1LG0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD1LC_1RF1RE_1RD0RD_1RG0LA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10717_04 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD1RC_1LF1LE_1LD0LD_1LG0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD1LC_1RF1RE_1RD0RD_1RG0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10717_05 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD1RC_1LF1LE_1LD0LD_1LG1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD1LC_1RF1RE_1RD0RD_1RG1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10717_06 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD1RE_---0LE_1LB0LF_1LE0LG_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD1LE_---0RE_1RB0RF_1RE0RG_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10717_07 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD1RE_---0LE_1LB0LF_1LE1LG_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD1LE_---0RE_1RB0RF_1RE1RG_0RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10717_08 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD1RE_---0LE_1LB0LF_1LE1LG_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD1LE_---0RE_1RB0RF_1RE1RG_0RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101101 d1a=1 *)
Lemma sbc7_10717_09 : ~halts (TM_from_str "1RB1RB_1RC0RB_0LD1RE_1LA1LE_0RA0LF_0LD0LG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101101 d1a=1 *)
Lemma sbc7_10717_10 : ~halts (TM_from_str "1RB1RB_1RC0RB_0LD1RE_1LG1LE_0RA0LF_0LD0RC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10717_11 : ~halts (TM_from_str "1RB1RB_1RC0RB_1LD0LG_0LA0LE_1LC1LF_1LA---_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LB_1RD0RG_0RA0RE_1RC1RF_1RA---_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10717_12 : ~halts (TM_from_str "1RB1RB_1RC0RB_1LD0LG_0LA0LE_1LC1LF_1LA---_0LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LB_1RD0RG_0RA0RE_1RC1RF_1RA---_0RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10717_13 : ~halts (TM_from_str "1RB1RB_1RC0RB_1LD0LG_1RC0LE_1LC1LF_1LA---_0LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LB_1RD0RG_1LC0RE_1RC1RF_1RA---_0RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10717_14 : ~halts (TM_from_str "1RB1RB_1RC0RB_1LD0RB_0LA0LE_1LF1LC_0RE0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LB_1RD0LB_0RA0RE_1RF1RC_0LE0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
