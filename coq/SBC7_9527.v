(* SBC7_9527.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9527) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_9527_00 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LF1LD_0RE---_0LC1LC_1RB0LB_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RF1RD_0LE---_0RC1RC_1LB0RB_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_9527_01 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LF1LD_1RA---_0LC1LF_1RB0LB_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LG_1RF1RD_1LA---_0RC1RF_1LB0RB_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_9527_02 : ~halts (TM_from_str "1RB1LE_1LC0RG_1RA0LD_0LE1LB_0RB1RF_---1RC_0RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000 d1=111 d1a=111 *)
Lemma sbc7_9527_03 : ~halts (TM_from_str "1RB1LE_1LC0RG_1RA0LD_1LB0LD_1LC1RF_0RF1RE_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F F (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0;0] [1;1;1] [0;0;0] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000 d1=111 d1a=111 *)
Lemma sbc7_9527_04 : ~halts (TM_from_str "1RB1LE_1LC0RG_1RA0LD_1LB0LD_1LD1RF_0RF1RE_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F F (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0;0] [1;1;1] [0;0;0] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9527_05 : ~halts (TM_from_str "1RB1LE_1LC0RG_1RA0LD_1LC0LB_---1RF_0LC0RA_0RF0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9527_06 : ~halts (TM_from_str "1RB1LE_1LC0RG_1RA0LD_1LC0LB_---1RF_0LC0RA_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9527_07 : ~halts (TM_from_str "1RB1LE_1LC0RG_1RA0LD_1LC0LD_---1RF_0LC0RA_0RF0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9527_08 : ~halts (TM_from_str "1RB1LE_1LC0RG_1RA0LD_1LC0LD_---1RF_0LC0RA_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9527_09 : ~halts (TM_from_str "1RB1LE_1LC0RG_1RA0LD_1LC0LD_1RC0RF_0RB1LA_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_9527_10 : ~halts (TM_from_str "1RB1LE_1LC0RG_1RA0LD_1LC1LB_1RA1RF_---1RC_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_9527_11 : ~halts (TM_from_str "1RB1LE_1LC0RG_1RA0LD_1LC1LB_1RA1RF_---1RC_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9527_12 : ~halts (TM_from_str "1RB1LE_1LC0RG_1RA0LD_1LC1RF_---1RF_0LC0RA_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9527_13 : ~halts (TM_from_str "1RB1LE_1LC0RG_1RA0LD_1LC1RF_---1RF_0LC0RA_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9527_14 : ~halts (TM_from_str "1RB1LE_1LC0RG_1RA0LD_1LC1RF_---1RF_0LC0RA_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
