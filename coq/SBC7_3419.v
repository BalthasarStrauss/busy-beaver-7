(* SBC7_3419.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3419) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3419_00 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1LG_1RA1RG_1LF1LA_0RE---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3419_01 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1LG_1RA1RG_1LF1LA_0RG---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3419_02 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1LG_1RA1RG_1LF1LA_1LA---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3419_03 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1LG_1RA1RG_1LF1LA_1LB---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3419_04 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1LG_1RA1RG_1LF1LA_1LC---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3419_05 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1LG_1RA1RG_1LF1LA_1LD---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3419_06 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1LG_1RA1RG_1LF1LA_1LG---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3419_07 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1LG_1RA1RG_1LF1LA_1RA---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3419_08 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1LG_1RA1RG_1LF1LA_1RB---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3419_09 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1LG_1RA1RG_1LF1LA_1RC---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3419_10 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1LG_1RA1RG_1LF1LA_1RG---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3419_11 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1RF_0LA0RB_0RC0LB_0RD1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3419_12 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1RF_0LA0RB_0RC0LB_0RD1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3419_13 : ~halts (TM_from_str "1RB0LE_0RC1LB_1RD0RA_1LA0RG_1LF1RG_0LA0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1RB_1LD0LA_1RA0LG_1RF1LG_0RA0RF_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3419_14 : ~halts (TM_from_str "1RB0LE_0RC1LB_1RD1LF_0LA---_1LA1LA_1RG0RG_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
