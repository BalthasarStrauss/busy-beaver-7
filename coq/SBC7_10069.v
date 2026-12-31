(* SBC7_10069.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10069) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_10069_00 : ~halts (TM_from_str "1RB1LF_1RC0LD_1RD0RG_1LE0RA_1RA0LF_0RB0LA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_10069_01 : ~halts (TM_from_str "1RB1LF_1RC0LD_1RD0RG_1LE0RA_1RA0LF_0RB0LA_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1111 *)
Lemma sbc7_10069_02 : ~halts (TM_from_str "1RB1LF_1RC0LD_1RD1RG_1LE0RB_1RE1RA_0RB0LA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_10069_03 : ~halts (TM_from_str "1RB1LF_1RC0LE_0LC1RD_1RE---_1LF0RB_0LG0LA_0RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10069_04 : ~halts (TM_from_str "1RB1LF_1RC0LE_0LC1RD_1RE---_1LF0RB_1LG0LA_0RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_10069_05 : ~halts (TM_from_str "1RB1LF_1RC0LE_0LC1RD_1RE---_1LF0RB_1LG0LA_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_10069_06 : ~halts (TM_from_str "1RB1LF_1RC0LE_0LC1RD_1RE---_1LF0RB_1LG0LA_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_10069_07 : ~halts (TM_from_str "1RB1LF_1RC0LE_0LC1RD_1RE---_1LF0RB_1LG0LA_1RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10069_08 : ~halts (TM_from_str "1RB1LF_1RC0LE_0LD0LE_1LE0RD_0LA0RA_0LB0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0RD0RE_1RE0LD_0RA0LA_0RB0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10069_09 : ~halts (TM_from_str "1RB1LF_1RC0LE_0LD0LE_1LE0RD_0LA0RA_0LB0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0RD0RE_1RE0LD_0RA0LA_0RB0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10069_10 : ~halts (TM_from_str "1RB1LF_1RC0LE_0LD0LE_1LE0RD_0LA0RA_0LB0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0RD0RE_1RE0LD_0RA0LA_0RB0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10069_11 : ~halts (TM_from_str "1RB1LF_1RC0LE_0LD0LE_1LE0RD_0LA0RA_0LB0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0RD0RE_1RE0LD_0RA0LA_0RB0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10069_12 : ~halts (TM_from_str "1RB1LF_1RC0LE_0LD0LE_1LE0RD_0LA0RA_0LB0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0RD0RE_1RE0LD_0RA0LA_0RB0RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10069_13 : ~halts (TM_from_str "1RB1LF_1RC0LE_0LD0LE_1LE0RD_0LA0RA_0LB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0RD0RE_1RE0LD_0RA0LA_0RB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10069_14 : ~halts (TM_from_str "1RB1LF_1RC0LE_0LD0LE_1LE0RD_0LA0RA_0LB1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0RD0RE_1RE0LD_0RA0LA_0RB1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
