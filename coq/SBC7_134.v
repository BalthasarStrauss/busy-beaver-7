(* SBC7_134.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 134) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_134_00 : ~halts (TM_from_str "1RB0LA_1LB0LC_0LD0RE_1RE1RG_0RF---_0RG0RC_0LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_134_01 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD0LA_0RE---_1LG1RF_0RG1RA_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_134_02 : ~halts (TM_from_str "1RB0LA_1LB0RC_1RE0LD_1LA0RG_1RD0RF_0RD---_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_134_03 : ~halts (TM_from_str "1RB0LA_1LB0RC_1RE0LD_1LA1RG_1RD0RF_0RD---_0LB0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_134_04 : ~halts (TM_from_str "1RB0LA_1LB0RC_1RE0LD_1LA1RG_1RD0RF_0RD---_0LB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_134_05 : ~halts (TM_from_str "1RB0LA_1LB0RC_1RF0LD_1LE0RC_1RD0LA_1RD0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_134_06 : ~halts (TM_from_str "1RB0LA_1LC---_1RE0LD_1LE0LG_1LC0RF_0RA1RG_1RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_1LE0RD_1RE0RG_1RC0LF_0LA1LG_1LE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_134_07 : ~halts (TM_from_str "1RB0LA_1LC0LC_1RD0LB_0LA0RE_1RF1RG_0RD0RF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_134_08 : ~halts (TM_from_str "1RB0LA_1LC0LC_1RD0LB_0LA0RE_1RF1RG_0RD0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_134_09 : ~halts (TM_from_str "1RB0LA_1LC0LE_---0RD_1RG1LA_0RC1LF_1RC1LA_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_134_10 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RE0LD_1LB0RC_1LF0RE_1RC0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RG_1LE0RD_1RB0LC_1RF0LE_1LC0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_134_11 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RA0LD_1LE0RA_1LF0LG_1LG1RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0LA0RD_1RE0LA_1RF0RG_1RG1LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_134_12 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RA0LD_1LE0RA_1RD0LF_0LC0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0LA0RD_1RE0LA_1LD0RF_0RC0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_134_13 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RA0LD_1LE0RE_1RB0LF_0LC0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0LA0RD_1RE0LE_1LB0RF_0RC0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_134_14 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RA0LD_1LE0RE_1RB0LF_0LC1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0LA0RD_1RE0LE_1LB0RF_0RC1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
