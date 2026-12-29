(* SBC7_5527.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5527) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5527_00 : ~halts (TM_from_str "1RB0RD_0LC1LB_1RD1LB_1RE1RF_---1RF_0RG0RA_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5527_01 : ~halts (TM_from_str "1RB0RD_0LC1LB_1RD1LB_1RE1RF_---1RF_0RG0RA_1RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5527_02 : ~halts (TM_from_str "1RB0RD_0LC1LB_1RD1LB_1RE1RF_---1RF_1RG0RA_0LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5527_03 : ~halts (TM_from_str "1RB0RD_0LC1LB_1RD1LB_1RE1RF_0LG1RF_0RE0RA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5527_04 : ~halts (TM_from_str "1RB0RD_0LC1LB_1RD1LB_1RE1RF_0LG1RF_0RE0RA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5527_05 : ~halts (TM_from_str "1RB0RD_0LC1LB_1RD1LB_1RE1RF_0LG1RF_0RE0RA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5527_06 : ~halts (TM_from_str "1RB0RD_0LC1LB_1RD1LB_1RE1RF_1LG1RF_0RE0RA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5527_07 : ~halts (TM_from_str "1RB0RD_0LC1LB_1RD1LB_1RE1RF_1LG1RF_0RE0RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5527_08 : ~halts (TM_from_str "1RB0RD_0LC1LB_1RD1LB_1RE1RF_1LG1RF_0RE0RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5527_09 : ~halts (TM_from_str "1RB0RD_0LC1LB_1RD1LB_1RE1RF_1LG1RF_0RE0RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5527_10 : ~halts (TM_from_str "1RB0RD_0LC1LC_0RF0LD_0LE1LG_1RC1LB_1LD0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1RC_0LF0RD_0RE1RG_1LC1RB_1RD0LD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_5527_11 : ~halts (TM_from_str "1RB0RD_0LC1LC_1LD0LB_0LE1LA_1RD0RF_0RG---_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1RC_1RD0RB_0RE1RA_1LD0LF_0LG---_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5527_12 : ~halts (TM_from_str "1RB0RD_0LC1LC_1RD1LB_0RE0LG_1RA1RF_0RA---_1LB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5527_13 : ~halts (TM_from_str "1RB0RD_0LC1LC_1RD1LB_0RE0LG_1RA1RF_0RA---_1RB0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_5527_14 : ~halts (TM_from_str "1RB0RD_0LC1LD_0RA1LC_1LE1RC_0LF---_0LG0LE_1RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1RD_0LA1RC_1RE1LC_0RF---_0RG0RE_1LC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.
