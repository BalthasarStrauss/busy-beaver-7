(* SBC7_11231.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11231) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11231_00 : ~halts (TM_from_str "1RB1RD_0LC0RG_1LD1LC_0LE0LB_1LF0RA_0RA---_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LG_1RD1RC_0RE0RB_1RF0LA_0LA---_1LD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11231_01 : ~halts (TM_from_str "1RB1RD_0LC0RG_1LD1LC_0LE0LB_1LF0RA_0RE---_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LG_1RD1RC_0RE0RB_1RF0LA_0LE---_0RF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11231_02 : ~halts (TM_from_str "1RB1RD_0LC0RG_1LD1LC_0LE0LB_1LF0RA_0RE---_0RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LG_1RD1RC_0RE0RB_1RF0LA_0LE---_0LD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11231_03 : ~halts (TM_from_str "1RB1RD_0LC0RG_1LD1LC_0LE0LB_1LF0RA_0RE---_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LG_1RD1RC_0RE0RB_1RF0LA_0LE---_1RF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11231_04 : ~halts (TM_from_str "1RB1RD_0LC0RG_1LD1LC_0LE0LB_1LF0RA_0RE---_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LG_1RD1RC_0RE0RB_1RF0LA_0LE---_1LD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11231_05 : ~halts (TM_from_str "1RB1RD_0LC0RG_1LD1LC_0LE0LB_1LF0RA_1LG---_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LG_1RD1RC_0RE0RB_1RF0LA_1RG---_1LD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_11231_06 : ~halts (TM_from_str "1RB1RD_0LC0RG_1LD1LC_0LE0LB_1LF0RA_1RD---_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LG_1RD1RC_0RE0RB_1RF0LA_1LD---_1LD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11231_07 : ~halts (TM_from_str "1RB1RD_0LC0RG_1LD1LC_1RE0LC_0LF0RA_---0RC_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11231_08 : ~halts (TM_from_str "1RB1RD_0LC0RG_1LD1LC_1RE0LC_0LF0RA_---1RC_0RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11231_09 : ~halts (TM_from_str "1RB1RD_0LC0RG_1LD1LC_1RE0LC_0LF0RA_---1RC_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11231_10 : ~halts (TM_from_str "1RB1RD_0LC0RG_1LD1LC_1RE0LC_0LF0RA_---1RC_0RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11231_11 : ~halts (TM_from_str "1RB1RD_0LC0RG_1LD1LC_1RE0LC_1LF0RA_---0LA_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11231_12 : ~halts (TM_from_str "1RB1RD_0LC0RG_1LD1LC_1RE0LC_1LF0RA_---0LC_0RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11231_13 : ~halts (TM_from_str "1RB1RD_0LC0RG_1LD1LC_1RE0LC_1LF0RA_---0LC_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11231_14 : ~halts (TM_from_str "1RB1RD_0LC0RG_1LD1LC_1RE0LC_1LF0RA_---0LC_0RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
