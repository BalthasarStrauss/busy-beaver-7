(* SBC7_14418.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14418) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14418_00 : ~halts (TM_from_str "1RB0LG_1LC1RC_0LG1LD_0RE0LB_1RC0LF_1LA---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LC_0RG1RD_0LE0RB_1LC0RF_1RA---_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14418_01 : ~halts (TM_from_str "1RB0LG_1LC1RC_0LG1LD_0RE0LD_0RA0LF_1LA---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LC_0RG1RD_0LE0RD_0LA0RF_1RA---_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14418_02 : ~halts (TM_from_str "1RB0LG_1LC1RC_0LG1LD_0RE0LD_0RA0LF_1LA---_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LC_0RG1RD_0LE0RD_0LA0RF_1RA---_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14418_03 : ~halts (TM_from_str "1RB0LG_1LC1RC_0LG1LD_0RE0LD_1RC0LF_1LA---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LC_0RG1RD_0LE0RD_1LC0RF_1RA---_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14418_04 : ~halts (TM_from_str "1RB0LG_1LC1RC_0LG1LD_0RE0LG_0RA0LF_1LA---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LC_0RG1RD_0LE0RG_0LA0RF_1RA---_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14418_05 : ~halts (TM_from_str "1RB0LG_1LC1RC_0LG1LD_0RE0LG_1RC0LF_1LA---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LC_0RG1RD_0LE0RG_1LC0RF_1RA---_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14418_06 : ~halts (TM_from_str "1RB0LG_1LC1RC_0RA0LD_0RE1LC_0LF0RB_1LA---_1LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14418_07 : ~halts (TM_from_str "1RB0LG_1LC1RC_0RE1RD_0LA0LE_1RG0LF_1LG---_0RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LC_0LE1LD_0RA0RE_1LG0RF_1RG---_0LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G G D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14418_08 : ~halts (TM_from_str "1RB0LG_1LC1RC_1LB0LD_1RE1LF_0RF---_0LA1RA_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LC_1RB0RD_1LE1RF_0LF---_0RA1LA_0RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14418_09 : ~halts (TM_from_str "1RB0LG_1LC1RC_1LG0LD_0LE0LD_1RF0LF_0RA1RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_14418_10 : ~halts (TM_from_str "1RB0LG_1LC1RC_1RE1LD_1RE1LF_---0RF_0LA1RA_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LC_1LE1RD_1LE1RF_---0LF_0RA1LA_1RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14418_11 : ~halts (TM_from_str "1RB0LG_1LC1RC_1RE1RD_1RF0LE_0RD0RC_0LA---_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14418_12 : ~halts (TM_from_str "1RB0LG_1LC1RC_1RF1RD_---0LE_0LF0RC_0RB1RG_1LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G F E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_14418_13 : ~halts (TM_from_str "1RB0LG_1LC1RD_---0LD_0RE1LE_0LF0RA_1RA0LG_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_14418_14 : ~halts (TM_from_str "1RB0LG_1LC1RD_---0LD_0RE1LE_0LF0RA_1RA0LG_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.
