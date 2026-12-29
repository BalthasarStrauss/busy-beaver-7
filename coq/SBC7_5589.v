(* SBC7_5589.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5589) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5589_00 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LD1RF_1RE0LG_---0RA_0RA0LB_1LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0RC_1RD1LF_1LE0RG_---0LA_0LA0RB_1RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5589_01 : ~halts (TM_from_str "1RB0RD_1LB0LC_1RD0LF_0RE1LG_0LA1RC_0RE0LD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5589_02 : ~halts (TM_from_str "1RB0RD_1LB0LC_1RD0LF_0RE1LG_0LA1RC_0RE0LF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5589_03 : ~halts (TM_from_str "1RB0RD_1LB0LC_1RD0LF_0RE1LG_0LA1RC_1RB0LD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5589_04 : ~halts (TM_from_str "1RB0RD_1LB0LC_1RD0LF_0RE1LG_0LF1RC_1RB0LD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_5589_05 : ~halts (TM_from_str "1RB0RD_1LB0LC_1RD1LC_1RA1RE_0RF0RG_---1LG_0LB1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_5589_06 : ~halts (TM_from_str "1RB0RD_1LB0LC_1RD1LG_0RE---_0RF1RE_0LA1RA_0LE0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G E A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5589_07 : ~halts (TM_from_str "1RB0RD_1LB0LC_1RD1LG_0RE---_0RF1RE_0LA1RA_0LE0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5589_08 : ~halts (TM_from_str "1RB0RD_1LB0RC_---0LD_1LE1RG_1LF0LE_1RA0LD_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0LC_---0RD_1RE1LG_1RF0RE_1LA0RD_0RG0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5589_09 : ~halts (TM_from_str "1RB0RD_1LB0RC_1RA0LD_1LE1LF_1LC0LE_0RG---_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0LC_1LA0RD_1RE1RF_1RC0RE_0LG---_0RB1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5589_10 : ~halts (TM_from_str "1RB0RD_1LB0RC_1RA0LD_1LE1RF_1LC0LE_0LB0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0LC_1LA0RD_1RE1LF_1RC0RE_0RB0LG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5589_11 : ~halts (TM_from_str "1RB0RD_1LB0RC_1RA0LD_1LE1RF_1LC0LE_0LB1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0LC_1LA0RD_1RE1LF_1RC0RE_0RB1LG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5589_12 : ~halts (TM_from_str "1RB0RD_1LB0RC_1RA0LD_1LE1RF_1LC0LE_0LB1RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0LC_1LA0RD_1RE1LF_1RC0RE_0RB1LG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5589_13 : ~halts (TM_from_str "1RB0RD_1LB0RC_1RA0LD_1LE1RF_1LC0LE_0LF0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0LC_1LA0RD_1RE1LF_1RC0RE_0RF0LG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5589_14 : ~halts (TM_from_str "1RB0RD_1LB0RC_1RA0LD_1LE1RF_1LC0LG_0LB0RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RB0LC_1LA0RD_1RE1LF_1RC0RG_0RB0LC_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
