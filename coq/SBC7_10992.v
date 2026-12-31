(* SBC7_10992.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10992) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10992_00 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD1RA_0LE0RF_1RG1RC_0RG0LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10992_01 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD1RB_0LE0RA_1LA1LF_0LB0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RD_1RD1LB_0RE0LA_1RA1RF_0RB0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10992_02 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD1RB_0LE0RA_1LA1LF_0LB0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RD_1RD1LB_0RE0LA_1RA1RF_0RB0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10992_03 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD1RB_0LE0RA_1LA1LF_0LB0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RD_1RD1LB_0RE0LA_1RA1RF_0RB0RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10992_04 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD1RB_0LE0RA_1LA1LF_0LB0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RD_1RD1LB_0RE0LA_1RA1RF_0RB0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10992_05 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD1RB_0LE0RA_1LA1LF_0LB0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RD_1RD1LB_0RE0LA_1RA1RF_0RB0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10992_06 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD1RB_0LE0RA_1LA1LF_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RD_1RD1LB_0RE0LA_1RA1RF_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10992_07 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD1RB_0LE0RA_1LA1LF_0LB1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RD_1RD1LB_0RE0LA_1RA1RF_0RB1RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10992_08 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD1RB_0LE0RA_1LA1LF_0LB1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RD_1RD1LB_0RE0LA_1RA1RF_0RB1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10992_09 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD1RB_0LE0RA_1LA1LF_0LB1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RD_1RD1LB_0RE0LA_1RA1RF_0RB1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10992_10 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD1RB_0LE0RA_1LA1LF_0LB1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RD_1RD1LB_0RE0LA_1RA1RF_0RB1RG_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10992_11 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD1RB_0LE0RA_1LA1LF_0LB1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RD_1RD1LB_0RE0LA_1RA1RF_0RB1RG_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10992_12 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD1RB_0LE0RA_1LA1LF_0LB1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RD_1RD1LB_0RE0LA_1RA1RF_0RB1RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10992_13 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD1RB_0LE0RG_1LA1LF_0LB1LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RD_1RD1LB_0RE0LG_1RA1RF_0RB1RD_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10992_14 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD1RB_0LE0RG_1LA1LF_0LB1LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RD_1RD1LB_0RE0LG_1RA1RF_0RB1RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
