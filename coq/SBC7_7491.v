(* SBC7_7491.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7491) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7491_00 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RD_0LE0RG_1RB1LF_0LB0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LD_0RE0LG_1LB1RF_0RB0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7491_01 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RD_0LE0RG_1RB1LF_0LB0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LD_0RE0LG_1LB1RF_0RB0LA_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7491_02 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RD_0LE1LG_1RB1LF_0LB0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LD_0RE1RG_1LB1RF_0RB0LA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7491_03 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RD_0LE1LG_1RB1LF_0LB1RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LD_0RE1RG_1LB1RF_0RB1LA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7491_04 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RD_0LE1LG_1RG1LF_0LB0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LD_0RE1RG_1LG1RF_0RB0LA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7491_05 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RD_0LE1RG_1RB1LF_0LB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LD_0RE1LG_1LB1RF_0RB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7491_06 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RD_0LE1RG_1RB1LF_0LB0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LD_0RE1LG_1LB1RF_0RB0LA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7491_07 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RD_0LE1RG_1RG1LF_0LB0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LD_0RE1LG_1LG1RF_0RB0LA_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7491_08 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA0LF_0LA0RD_0RG---_1RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA0RF_0RA0LD_0LG---_1LG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7491_09 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA0LF_0LA0RD_0RG0LB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA0RF_0RA0LD_0LG0RB_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7491_10 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA0LF_0LA1RB_0RG---_1RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA0RF_0RA1LB_0LG---_1LG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7491_11 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA0LF_0LA1RB_0RG0LB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA0RF_0RA1LB_0LG0RB_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7491_12 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA0LG_0LA0RF_0LA---_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA0RG_0RA0LF_0RA---_1LA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7491_13 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA0LG_0LA1RF_0RC---_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA0RG_0RA1LF_0LC---_1LA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100001 d1=101001 d1a=101 *)
Lemma sbc7_7491_14 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RE_0LA0LG_1LE1RF_0RC0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LE_0RA0RG_1RE1LF_0LC0LE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;1;0;0;1] [0;1;0;1;0;1] [1;0;1] [0;0;0;1] 15000%N. Qed.
