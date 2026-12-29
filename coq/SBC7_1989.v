(* SBC7_1989.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1989) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1989_00 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LG_0LA1RE_0RF---_1RB0RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RG_0RA1LE_0LF---_1LB0LF_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1989_01 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LG_0LA1RE_0RF---_1RB0RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RG_0RA1LE_0LF---_1LB0LF_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1989_02 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LG_0LA1RE_0RF---_1RB0RF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RG_0RA1LE_0LF---_1LB0LF_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1989_03 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LG_0LA1RE_0RF---_1RB0RF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RG_0RA1LE_0LF---_1LB0LF_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1989_04 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LG_0LA1RE_0RF---_1RB0RF_1RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RG_0RA1LE_0LF---_1LB0LF_1LC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1989_05 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LG_0LA1RE_0RF0LG_1RB0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RG_0RA1LE_0LF0RG_1LB0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1989_06 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LG_0LA1RE_0RF0LG_1RB0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RG_0RA1LE_0LF0RG_1LB0LA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1989_07 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LG_0LA1RE_0RF0LG_1RB0RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RG_0RA1LE_0LF0RG_1LB0LF_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1989_08 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LG_0LA1RE_0RF0RA_1RB0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RG_0RA1LE_0LF0LA_1LB0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1989_09 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LG_0LA1RE_0RF0RA_1RB0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RG_0RA1LE_0LF0LA_1LB0LA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1989_10 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LG_0LA1RE_0RF0RA_1RB0RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RG_0RA1LE_0LF0LA_1LB0LF_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1989_11 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LG_0LA1RE_0RF0RF_1RB0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RG_0RA1LE_0LF0LF_1LB0LA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1989_12 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LG_0LA1RE_0RF0RF_1RB0RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RG_0RA1LE_0LF0LF_1LB0LF_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1989_13 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LG_0LA1RE_0RF1LB_1RB0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RG_0RA1LE_0LF1RB_1LB0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_1989_14 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB1LG_0LA1RE_0RF1LB_1RB0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB1RG_0RA1LE_0LF1RB_1LB0LA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.
