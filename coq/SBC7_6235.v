(* SBC7_6235.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6235) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6235_00 : ~halts (TM_from_str "1RB0RF_1LC---_1RD1LC_1RF1LE_0LE0LC_1RE1RG_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6235_01 : ~halts (TM_from_str "1RB0RF_1LC---_1RD1LC_1RF1LE_0RA0LC_1RE1RG_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6235_02 : ~halts (TM_from_str "1RB0RF_1LC---_1RD1LC_1RF1LE_0RB0LC_1RE1RG_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6235_03 : ~halts (TM_from_str "1RB0RF_1LC---_1RD1LC_1RF1LE_1LC0LC_1RE1RG_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6235_04 : ~halts (TM_from_str "1RB0RF_1LC---_1RD1LC_1RF1LE_1LF0LC_1RE1RG_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110011 d1=111111 d1a=1 *)
Lemma sbc7_6235_05 : ~halts (TM_from_str "1RB0RF_1LC---_1RE1LD_1LE1LB_1RA0LG_0RE0LF_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1LE1RD_1RE1RB_1LA0RG_0LE0RF_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110011 d1=111111 d1a=1 *)
Lemma sbc7_6235_06 : ~halts (TM_from_str "1RB0RF_1LC---_1RE1LD_1LE1LB_1RA0LG_0RE1RA_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1LE1RD_1RE1RB_1LA0RG_0LE1LA_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6235_07 : ~halts (TM_from_str "1RB0RF_1LC---_1RF0LD_0RE0LF_1LB1RG_0LA0RE_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6235_08 : ~halts (TM_from_str "1RB0RF_1LC---_1RF1LD_0RE1RG_1RB0LB_1RD1LF_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6235_09 : ~halts (TM_from_str "1RB0RF_1LC---_1RF1LD_1LE0LC_0LC1RC_1RE1RG_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001111 d1=111111 d1a=11111 *)
Lemma sbc7_6235_10 : ~halts (TM_from_str "1RB0RF_1LC---_1RF1LD_1LE1LB_1RA0LG_0RE0LF_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1LF1RD_1RE1RB_1LA0RG_0LE0RF_0RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6235_11 : ~halts (TM_from_str "1RB0RF_1LC---_1RF1LD_1LE1RD_0LC0LC_0RA1RG_0RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6235_12 : ~halts (TM_from_str "1RB0RF_1LC---_1RF1LD_1LE1RD_0LC0LC_0RA1RG_0RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6235_13 : ~halts (TM_from_str "1RB0RF_1LC---_1RF1LD_1LE1RD_0LC0LG_0RA1RG_0RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6235_14 : ~halts (TM_from_str "1RB0RF_1LC---_1RG0LD_0RE1LF_1LF1RC_0LC0RG_0RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
