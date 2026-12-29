(* SBC7_4092.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4092) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4092_00 : ~halts (TM_from_str "1RB0LF_1LC1LF_0LE0RD_0RB0LD_1RA0LD_---0RG_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_4092_01 : ~halts (TM_from_str "1RB0LF_1LC1LF_0RF0LD_0LE0LC_1LB1LG_0RA1RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RF_0LF0RD_0RE0RC_1RB1RG_0LA1LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4092_02 : ~halts (TM_from_str "1RB0LF_1LC1LF_0RG0LD_1LE1LC_1RA1RC_---1RE_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_4092_03 : ~halts (TM_from_str "1RB0LF_1LC1LF_1LB0LD_0LE0LC_1LA1LG_0RA1RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RF_1RB0RD_0RE0RC_1RA1RG_0LA1LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;1;0;1;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4092_04 : ~halts (TM_from_str "1RB0LF_1LC1LF_1LD0RD_0LF0RE_0RC0LA_1RE1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RF_1RD0LD_0RF0LE_0LC0RA_1LE1RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_4092_05 : ~halts (TM_from_str "1RB0LF_1LC1LF_1RF0LD_0LE0LC_1LA1LG_0RA1RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RF_1LF0RD_0RE0RC_1RA1RG_0LA1LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4092_06 : ~halts (TM_from_str "1RB0LF_1LC1LF_1RF0LD_0LE0RC_1LB---_0LB1RG_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RF_1LF0RD_0RE0LC_1RB---_0RB1LG_0LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4092_07 : ~halts (TM_from_str "1RB0LF_1LC1LG_---0RD_1RE1RD_1LF0RG_1RD0LB_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RG_---0LD_1LE1LD_1RF0LG_1LD0RB_1RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4092_08 : ~halts (TM_from_str "1RB0LF_1LC1LG_0LA0RD_0LA1RE_1LA1RB_1LG---_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RG_0RA0LD_0RA1LE_1RA1LB_1RG---_1LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4092_09 : ~halts (TM_from_str "1RB0LF_1LC1LG_0LD1LC_1RE0LB_1RA1RA_---0RD_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RG_0RD1RC_1LE0RB_1LA1LA_---0LD_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4092_10 : ~halts (TM_from_str "1RB0LF_1LC1LG_0LD1LC_1RE0LB_1RA1RA_---0RD_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RG_0RD1RC_1LE0RB_1LA1LA_---0LD_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4092_11 : ~halts (TM_from_str "1RB0LF_1LC1LG_0LD1LC_1RE0LB_1RA1RA_---0RD_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RG_0RD1RC_1LE0RB_1LA1LA_---0LD_1RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4092_12 : ~halts (TM_from_str "1RB0LF_1LC1LG_0LD1LC_1RE0LB_1RA1RA_---0RD_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RG_0RD1RC_1LE0RB_1LA1LA_---0LD_1RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4092_13 : ~halts (TM_from_str "1RB0LF_1LC1LG_0LD1LC_1RE0LB_1RA1RA_---0RD_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RG_0RD1RC_1LE0RB_1LA1LA_---0LD_1LA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4092_14 : ~halts (TM_from_str "1RB0LF_1LC1LG_0LD1LC_1RE0LB_1RA1RA_---0RD_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1RG_0RD1RC_1LE0RB_1LA1LA_---0LD_1LA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.
