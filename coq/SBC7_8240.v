(* SBC7_8240.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8240) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_8240_00 : ~halts (TM_from_str "1RB1LD_1LC0LA_1LA0RC_1LE1LG_1RF0RE_0RB1RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RA_1RA0LC_1RE1RG_1LF0LE_0LB1LF_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8240_01 : ~halts (TM_from_str "1RB1LD_1LC0LA_1LG1LD_0LE0LB_1RF0RE_0RC1RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RA_1RG1RD_0RE0RB_1LF0LE_0LC1LF_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8240_02 : ~halts (TM_from_str "1RB1LD_1LC0LA_1LG1LD_1LE0LB_0RE0RF_0RC1RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RA_1RG1RD_1RE0RB_0LE0LF_0LC1LF_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8240_03 : ~halts (TM_from_str "1RB1LD_1LC0LA_1LG1LD_1LE0LB_0RF0RF_0RC1RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RA_1RG1RD_1RE0RB_0LF0LF_0LC1LF_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8240_04 : ~halts (TM_from_str "1RB1LD_1LC0LA_1LG1LD_1LE0LB_1RF0RF_0RC1RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RA_1RG1RD_1RE0RB_1LF0LF_0LC1LF_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110 d1=100 d1a=- *)
Lemma sbc7_8240_05 : ~halts (TM_from_str "1RB1LD_1LC0LA_1RE0LD_1LE1LB_1RF0LG_0LA1RC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RA_1LE0RD_1RE1RB_1LF0RG_0RA1LC_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0] [1;0;0] [1;1;1] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_8240_06 : ~halts (TM_from_str "1RB1LD_1LC0LA_1RF1LD_1LE0LG_0LC---_0RG1RC_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_8240_07 : ~halts (TM_from_str "1RB1LD_1LC0LA_1RF1RB_1LE0LG_0LC---_0RG1RC_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8240_08 : ~halts (TM_from_str "1RB1LD_1LC0LB_---1LD_1LE0RB_1RF1LE_1LE1RG_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8240_09 : ~halts (TM_from_str "1RB1LD_1LC0LB_---1LD_1RE0RB_1RF1LE_1LE1RG_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8240_10 : ~halts (TM_from_str "1RB1LD_1LC0LB_0RA0LB_1RE0RG_1LC0RF_1RD0LB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8240_11 : ~halts (TM_from_str "1RB1LD_1LC0LB_0RA0LB_1RE0RG_1LC0RF_1RD1RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_8240_12 : ~halts (TM_from_str "1RB1LD_1LC0LB_1LE0RD_0LB0RD_1RF1LG_1RA0RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RB_1RE0LD_0RB0LD_1LF1RG_1LA0LF_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_8240_13 : ~halts (TM_from_str "1RB1LD_1LC0LB_1LE1RA_0LB0RD_1RF1LG_1RA0RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RB_1RE1LA_0RB0LD_1LF1RG_1LA0LF_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8240_14 : ~halts (TM_from_str "1RB1LD_1LC0LB_1RA0LB_0RC0RE_1RF1LF_1RD0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
