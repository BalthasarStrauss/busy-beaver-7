(* SBC7_2892.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2892) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_2892_00 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD0LG_1LE0RA_0RE1LF_1LA---_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LC_1RD0RG_1RE0LA_0LE1RF_1RA---_0LA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_2892_01 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD0LG_1LE0RA_1LA0LF_0RD---_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LC_1RD0RG_1RE0LA_1RA0RF_0LD---_0LA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_2892_02 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD0LG_1LE0RA_1LA1LF_1LA---_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LC_1RD0RG_1RE0LA_1RA1RF_1RA---_0LA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_2892_03 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD0LG_1LE0RA_1LA1LF_1LA---_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LC_1RD0RG_1RE0LA_1RA1RF_1RA---_0LA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_2892_04 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD1LG_1LE0RA_1LA0LF_0RD---_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LC_1RD1RG_1RE0LA_1RA0RF_0LD---_1LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_2892_05 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD1LG_1LE0RA_1LA0LF_0RD---_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LC_1RD1RG_1RE0LA_1RA0RF_0LD---_1LG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_2892_06 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD1LG_1LE0RA_1LA1LF_1LA---_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LC_1RD1RG_1RE0LA_1RA1RF_1RA---_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2892_07 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD1RE_0LA1LD_0RF0RB_1LA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2892_08 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD1RE_0LA1LD_0RG0RF_---0RC_1LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2892_09 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD1RE_0LA1LD_0RG0RF_---0RC_1LA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2892_10 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD1RE_0LA1LD_0RG0RF_---0RC_1LE1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2892_11 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD1RE_0LA1LD_1RF0RB_0RC0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2892_12 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD1RE_0LA1LD_1RF0RB_0RC0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2892_13 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD1RE_0LA1LD_1RF0RB_0RC0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2892_14 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD1RE_0LA1LD_1RF0RB_0RC0RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
