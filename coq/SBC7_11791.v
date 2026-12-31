(* SBC7_11791.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11791) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11791_00 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LD1RD_1RE0LE_0RB0LC_0RG---_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11791_01 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LE0RD_0RB0LB_1RD0RG_0RC1LA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11791_02 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LE0RD_0RB0LB_1RD1LC_0RC1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11791_03 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LE0RD_0RB0LD_1RD0LD_0RC1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_11791_04 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LE1LD_0LE0LG_0RA1LB_0LC0LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_0RE1RD_0RE0RG_0LA1RB_0RC0RB_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_11791_05 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LE1LD_0LE0LG_0RA1LB_0LC0LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_0RE1RD_0RE0RG_0LA1RB_0RC0RC_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_11791_06 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LE1LD_0LE0LG_0RA1LB_1LB0LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_0RE1RD_0RE0RG_0LA1RB_1RB0RC_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11791_07 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LF0RD_---0RE_0RB1RC_1RG0LE_0LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_11791_08 : ~halts (TM_from_str "1RB1RE_1LC1RF_0RA1LD_0LE0LG_0RA1LB_0LC0LB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_0LA1RD_0RE0RG_0LA1RB_0RC0RB_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_11791_09 : ~halts (TM_from_str "1RB1RE_1LC1RF_0RA1LD_0LE0LG_0RA1LB_0LC0LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_0LA1RD_0RE0RG_0LA1RB_0RC0RB_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_11791_10 : ~halts (TM_from_str "1RB1RE_1LC1RF_0RA1LD_0LE0LG_0RA1LB_0LC0LC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_0LA1RD_0RE0RG_0LA1RB_0RC0RC_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_11791_11 : ~halts (TM_from_str "1RB1RE_1LC1RF_0RA1LD_0LE0LG_0RA1LB_0LC0LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_0LA1RD_0RE0RG_0LA1RB_0RC0RC_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_11791_12 : ~halts (TM_from_str "1RB1RE_1LC1RF_0RA1LD_0LE0LG_0RA1LB_1LB0LC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_0LA1RD_0RE0RG_0LA1RB_1RB0RC_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_11791_13 : ~halts (TM_from_str "1RB1RE_1LC1RF_0RA1LD_0LE0LG_0RA1LB_1LB0LC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_0LA1RD_0RE0RG_0LA1RB_1RB0RC_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_11791_14 : ~halts (TM_from_str "1RB1RE_1LC1RF_0RB1LD_0LE0LG_0RA1LB_0LC0LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_0LB1RD_0RE0RG_0LA1RB_0RC0RB_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
