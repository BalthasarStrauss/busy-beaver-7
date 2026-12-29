(* SBC7_3066.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3066) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3066_00 : ~halts (TM_from_str "1RB0LD_1RC1RG_0LD---_1RE1LA_1LF1RG_0RD1LF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3066_01 : ~halts (TM_from_str "1RB0LD_1RC1RG_0LD---_1RE1LA_1LF1RG_1RB1LF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3066_02 : ~halts (TM_from_str "1RB0LD_1RC1RG_0LD0RA_1LE1RD_0RD0LF_1RA0LD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_3066_03 : ~halts (TM_from_str "1RB0LD_1RC1RG_0LD0RA_1LE1RD_1LB0LF_1RA0LD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3066_04 : ~halts (TM_from_str "1RB0LD_1RC1RG_0RD0LF_1LE1RF_0RD1LG_1LE0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=101010 d1a=1 *)
Lemma sbc7_3066_05 : ~halts (TM_from_str "1RB0LD_1RC1RG_0RD0RF_1LE0LF_0RD0LB_1LA1RB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;1;0;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_3066_06 : ~halts (TM_from_str "1RB0LD_1RC1RG_0RD0RF_1LE0LF_0RD0RB_1LA1RB_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;0;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3066_07 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0LF_1RB1LE_0LB1LB_0LD0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LG_1RA0RF_1LB1RE_0RB1RB_0RD0LA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3066_08 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0LF_1RB1LE_0LB1LB_0LD0RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LG_1RA0RF_1LB1RE_0RB1RB_0RD0LD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3066_09 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0LF_1RB1LE_0LB1LF_0LD0RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LG_1RA0RF_1LB1RE_0RB1RF_0RD0LD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3066_10 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0RA_0RE1LD_0LC1RF_0LA0RB_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_3066_11 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0RA_0RE1LD_0LC1RF_0LA0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3066_12 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0RA_1LA0LE_0LF1RF_0RB1RC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3066_13 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0RA_1LA0LE_0LF1RF_0RG1RC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_3066_14 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0RA_1LE1LD_0LF0LG_0LG---_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LG_1RA0LA_1RE1RD_0RF0RG_0RG---_1RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.
