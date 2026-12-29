(* SBC7_7438.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7438) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7438_00 : ~halts (TM_from_str "1RB1LC_0LC0RA_1RE1LD_1LB0RF_0RD0LG_0LC1LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LA_1LE1RD_1RB0LF_0LD0RG_0RC1RE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7438_01 : ~halts (TM_from_str "1RB1LC_0LC0RB_0RE1RD_1LE0LG_1RB0LF_1LD0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LB_0LE1LD_1RE0RG_1LB0RF_1RD0LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7438_02 : ~halts (TM_from_str "1RB1LC_0LC0RC_0LD1LB_1RD1RE_0RF0RG_1RA0RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7438_03 : ~halts (TM_from_str "1RB1LC_0LC0RC_0LD1LB_1RD1RE_0RF0RG_1RA0RD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7438_04 : ~halts (TM_from_str "1RB1LC_0LC0RC_0LD1LB_1RD1RE_0RF0RG_1RA0RD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_7438_05 : ~halts (TM_from_str "1RB1LC_0LC0RC_0LD1LB_1RD1RE_0RF0RG_1RA0RD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7438_06 : ~halts (TM_from_str "1RB1LC_0LC0RC_0LE0RD_1LA0RE_0RF0LG_1LG1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LC_0RE0LD_1RA0LE_0LF0RG_1RG1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7438_07 : ~halts (TM_from_str "1RB1LC_0LC0RC_0LE0RD_1LA1RB_0RF0LG_1LE1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LC_0RE0LD_1RA1LB_0LF0RG_1RE1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7438_08 : ~halts (TM_from_str "1RB1LC_0LC0RC_0LE0RD_1LE0RG_0RF0LG_1LG1LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LC_0RE0LD_1RE0LG_0LF0RG_1RG1RA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7438_09 : ~halts (TM_from_str "1RB1LC_0LC0RC_1LE0RD_1LA0LF_0LA1RG_0RA0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LC_1RE0LD_1RA0RF_0RA1LG_0LA0RE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7438_10 : ~halts (TM_from_str "1RB1LC_0LC0RC_1LE0RD_1LA0RD_0LA0LF_0RF0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LC_1RE0LD_1RA0LD_0RA0RF_0LF0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7438_11 : ~halts (TM_from_str "1RB1LC_0LC0RC_1LE0RD_1LA0RD_0LA0RF_---0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LC_1RE0LD_1RA0LD_0RA0LF_---0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7438_12 : ~halts (TM_from_str "1RB1LC_0LC0RC_1LE0RD_1LA0RD_0LA1RF_---0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LC_1RE0LD_1RA0LD_0RA1LF_---0RG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7438_13 : ~halts (TM_from_str "1RB1LC_0LC0RC_1LE0RD_1LA0RE_0LA0RF_---0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LC_1RE0LD_1RA0LE_0RA0LF_---0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7438_14 : ~halts (TM_from_str "1RB1LC_0LC0RC_1LE0RD_1LA0RE_0LA1RF_---0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LC_1RE0LD_1RA0LE_0RA1LF_---0RG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
