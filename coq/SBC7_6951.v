(* SBC7_6951.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6951) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6951_00 : ~halts (TM_from_str "1RB1LA_0LC1LF_0RF0LD_0LE0RG_1LA1LB_1LD1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC1RF_0LF0RD_0RE0LG_1RA1RB_1RD1RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6951_01 : ~halts (TM_from_str "1RB1LA_0LC1LG_0LE1RD_1LE0LC_1RG0LF_1LD0RA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC1RG_0RE1LD_1RE0RC_1LG0RF_1RD0LA_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_6951_02 : ~halts (TM_from_str "1RB1LA_0LC1RC_0LE1RD_1LA0RB_1LB0RF_0RG---_0RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_6951_03 : ~halts (TM_from_str "1RB1LA_0LC1RC_0LE1RD_1LA0RB_1LB0RF_0RG---_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_6951_04 : ~halts (TM_from_str "1RB1LA_0LC1RC_0LE1RD_1LA0RB_1LB0RF_0RG---_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_6951_05 : ~halts (TM_from_str "1RB1LA_0LC1RC_0LE1RD_1LA0RB_1LB0RF_0RG---_1LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6951_06 : ~halts (TM_from_str "1RB1LA_0LC1RC_0RD0RB_1RE0LF_1LD0RG_1LA0LE_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6951_07 : ~halts (TM_from_str "1RB1LA_0LC1RC_1RD0RB_1RE0LF_1LD0RG_0LE1LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6951_08 : ~halts (TM_from_str "1RB1LA_0LC1RD_0LA0RD_1RE0LG_1RF---_1LA0RG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_6951_09 : ~halts (TM_from_str "1RB1LA_0LC1RD_0LA0RD_1RE0LG_1RF---_1RG0RG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6951_10 : ~halts (TM_from_str "1RB1LA_0LC1RD_0LF1LA_0RE0RG_0RF0LF_1LC---_0RD1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6951_11 : ~halts (TM_from_str "1RB1LA_0LC1RD_0LF1LA_0RE0RG_0RF0RB_1LC---_0RD1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6951_12 : ~halts (TM_from_str "1RB1LA_0LC1RD_1LA1RD_1RE0RC_1RF0LG_0LE---_1RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6951_13 : ~halts (TM_from_str "1RB1LA_0LC1RD_1LA1RD_1RE0RC_1RF0LG_1LE---_1RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6951_14 : ~halts (TM_from_str "1RB1LA_0LC1RD_1LD1LA_0RE0RG_0RF0LF_1LC---_0RD1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
