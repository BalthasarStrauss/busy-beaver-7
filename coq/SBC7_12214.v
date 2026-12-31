(* SBC7_12214.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12214) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12214_00 : ~halts (TM_from_str "1RB1RG_0LC0RA_0RF0LD_0LE1LG_1RC1LB_1LD0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LA_0LF0RD_0RE1RG_1LC1RB_1RD0LD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12214_01 : ~halts (TM_from_str "1RB1RG_0LC0RA_1LE0RD_1LB0LB_1RB0LF_1LC0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LA_1RE0LD_1RB0RB_1LB0RF_1RC0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12214_02 : ~halts (TM_from_str "1RB1RG_0LC0RA_1LE0RD_1LB0LB_1RB0LF_1LC0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LA_1RE0LD_1RB0RB_1LB0RF_1RC0LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12214_03 : ~halts (TM_from_str "1RB1RG_0LC0RA_1LE0RD_1LB0LB_1RB0LF_1LC0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LA_1RE0LD_1RB0RB_1LB0RF_1RC0LE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12214_04 : ~halts (TM_from_str "1RB1RG_0LC0RA_1LE0RD_1LB0LB_1RB0LF_1LC0RE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LA_1RE0LD_1RB0RB_1LB0RF_1RC0LE_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12214_05 : ~halts (TM_from_str "1RB1RG_0LC0RA_1LE0RD_1LB0LB_1RF0LF_1LC0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LA_1RE0LD_1RB0RB_1LF0RF_1RC0LA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12214_06 : ~halts (TM_from_str "1RB1RG_0LC0RA_1LE0RD_1LB0LB_1RF0LF_1LC0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LA_1RE0LD_1RB0RB_1LF0RF_1RC0LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12214_07 : ~halts (TM_from_str "1RB1RG_0LC0RA_1RD0LD_0RE1LB_1LF1RC_0LC0RD_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12214_08 : ~halts (TM_from_str "1RB1RG_0LC0RA_1RD0LD_1RA1RE_1LF---_0RG1LF_0RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010000 d1=010010 d1a=01001 *)
Lemma sbc7_12214_09 : ~halts (TM_from_str "1RB1RG_0LC0RA_1RD0RC_1LE0RB_1RC0LF_1LD0RB_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12214_10 : ~halts (TM_from_str "1RB1RG_0LC0RA_1RD1RC_1RE0LF_0LD1RB_0LC1LF_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12214_11 : ~halts (TM_from_str "1RB1RG_0LC0RA_1RE1RD_1LE1LD_1RF0LD_---1RA_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12214_12 : ~halts (TM_from_str "1RB1RG_0LC0RA_1RE1RD_1LE1LD_1RF0LD_---1RA_1LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12214_13 : ~halts (TM_from_str "1RB1RG_0LC0RB_0RD1LD_1RE0LF_1LF1RA_1LB0RF_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_12214_14 : ~halts (TM_from_str "1RB1RG_0LC0RB_1RE1LD_0LB1LD_0RF0RE_0RA0LB_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.
