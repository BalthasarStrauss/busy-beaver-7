(* SBC7_3933.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3933) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3933_00 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA---_1RE1RF_1LD1RG_0LB1LA_0RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_3933_01 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA---_1RE1RG_0LA1LB_1LD1LA_0RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_3933_02 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA---_1RE1RG_0LA1RG_1LD1LA_0RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3933_03 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RA_1LE---_0LF1LE_1RB0LG_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0LA_1RE---_0RF1RE_1LB0RG_1RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3933_04 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RA_1LE1LG_0LF1LE_1RB0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0LA_1RE1RG_0RF1RE_1LB0RD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_3933_05 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RA_1LE1LG_0LF1LE_1RG0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0LA_1RE1RG_0RF1RE_1LG0RD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3933_06 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA1LA_1RE---_0LF0RA_1LG1RF_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_3933_07 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA1LA_1RE---_0LF0RA_1LG1RF_0RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3933_08 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA1RE_1LC1RF_0RB1RC_0LB0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3933_09 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA1RE_1LC1RG_0RB1RC_0LB1LA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3933_10 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA1RE_1LC1RG_0RB1RC_0LB1LA_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3933_11 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA1RE_1LC1RG_0RB1RC_0LB1LA_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3933_12 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA1RG_0LD1RE_1RC---_0LB1LA_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3933_13 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA1RG_0LD1RE_1RC---_0LB1LA_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3933_14 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA1RG_0LD1RE_1RC---_0LB1LA_0RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.
