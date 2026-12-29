(* SBC7_5984.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5984) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_5984_00 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB0LG_0RF1RA_0LA1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB0RG_0LF1LA_0RA1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_5984_01 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB0LG_0RF1RA_0LA1RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB0RG_0LF1LA_0RA1LA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_5984_02 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB0LG_0RF1RA_0LA1RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB0RG_0LF1LA_0RA1LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_5984_03 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB0LG_0RF1RA_1LA1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB0RG_0LF1LA_1RA1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_5984_04 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB0LG_0RF1RA_1LA1RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB0RG_0LF1LA_1RA1LA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_5984_05 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB0LG_1RF1RA_1LB1LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB0RG_1LF1LA_1RB1RA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_5984_06 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB0LG_1RF1RA_1LC1LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB0RG_1LF1LA_1RC1RA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_5984_07 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB0LG_1RF1RA_1LC1LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB0RG_1LF1LA_1RC1RA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_5984_08 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB0LG_1RF1RA_1LC1LA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB0RG_1LF1LA_1RC1RA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_5984_09 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB0LG_1RF1RA_1LF1LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB0RG_1LF1LA_1RF1RA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_5984_10 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB0LG_1RF1RA_1LF1LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB0RG_1LF1LA_1RF1RA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_5984_11 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB0LG_1RF1RA_1LF1LA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB0RG_1LF1LA_1RF1RA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_5984_12 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB1LG_0RF1LE_1LA1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB1RG_0LF1RE_1RA1LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_5984_13 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB1LG_0RF1RA_0LA1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB1RG_0LF1LA_0RA1LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_5984_14 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB1LG_0RF1RA_1LA1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB1RG_0LF1LA_1RA1LA_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.
