(* SBC7_6950.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6950) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_6950_00 : ~halts (TM_from_str "1RB1LA_0LC0RG_0LF1RD_1LE---_1RE0LC_1LG0RG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LG_0RF1LD_1RE---_1LE0RC_1RG0LG_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_6950_01 : ~halts (TM_from_str "1RB1LA_0LC0RG_0LF1RD_1LE---_1RE0LC_1LG1LA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LG_0RF1LD_1RE---_1LE0RC_1RG1RA_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_6950_02 : ~halts (TM_from_str "1RB1LA_0LC0RG_0LF1RD_1LE---_1RE0LC_1LG1LG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LG_0RF1LD_1RE---_1LE0RC_1RG1RG_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_6950_03 : ~halts (TM_from_str "1RB1LA_0LC0RG_0LF1RD_1LE---_1RE0LC_1RC1LG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LG_0RF1LD_1RE---_1LE0RC_1LC1RG_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_6950_04 : ~halts (TM_from_str "1RB1LA_0LC0RG_1LF0LD_0RE---_1LC0RA_0LG0LB_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LG_1RF0RD_0LE---_1RC0LA_0RG0RB_1RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110 d1=111 d1a=111 *)
Lemma sbc7_6950_05 : ~halts (TM_from_str "1RB1LA_0LC0RG_1RD1LC_0RE1RE_1RA1RF_0LA0RD_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0] [1;1;1] [1;1;1] [1;1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_6950_06 : ~halts (TM_from_str "1RB1LA_0LC1LB_1RE1LD_1RA0LC_1RF0RG_1RD1RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_6950_07 : ~halts (TM_from_str "1RB1LA_0LC1LC_1LF0RD_1RE0LC_0RC0RG_0LA0LD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_6950_08 : ~halts (TM_from_str "1RB1LA_0LC1LC_1LF0RD_1RE0LC_0RC1RG_0LA0RC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6950_09 : ~halts (TM_from_str "1RB1LA_0LC1LD_0RG1RD_0RE0LA_1RF1RC_1LA1LB_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6950_10 : ~halts (TM_from_str "1RB1LA_0LC1LD_0RG1RD_0RE0LA_1RF1RC_1LA1LE_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6950_11 : ~halts (TM_from_str "1RB1LA_0LC1LD_0RG1RD_0RE0LA_1RF1RC_1LA1RD_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6950_12 : ~halts (TM_from_str "1RB1LA_0LC1LD_1LA1RD_0RE0LA_1RC1RF_0RG1RD_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6950_13 : ~halts (TM_from_str "1RB1LA_0LC1LE_---1LD_1RA0LC_---1RF_1RD1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6950_14 : ~halts (TM_from_str "1RB1LA_0LC1LE_---1LD_1RA0LC_1RF0RB_1RD1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
