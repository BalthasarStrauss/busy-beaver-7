(* SBC7_3495.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3495) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_3495_00 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD1RG_0LE0LA_1RD1LF_1LB1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LE_1LD1LG_0RE0RA_1LD1RF_1RB1RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_3495_01 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD1RG_0LE0RC_0LF1LE_1RG1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LE_1LD1LG_0RE0LC_0RF1RE_1LG1RD_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_3495_02 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD1RG_1LA0RE_1RC0LF_1LA1LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3495_03 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LC1LD_0RA0RF_1LA1LE_1RD1RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3495_04 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD---_0LA0RG_1LA1LE_1RG1RD_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3495_05 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD---_1LA0RF_1LA1LE_1RA1RG_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3495_06 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD---_1LA0RF_1LA1LE_1RD1RG_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3495_07 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD0LG_1LE0RD_0RF1LC_1LA0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LF_0RD0RG_1RE0LD_0LF1RC_1RA0LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3495_08 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD0LG_1LE0RE_0RF1LC_1LA0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LF_0RD0RG_1RE0LE_0LF1RC_1RA0LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3495_09 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD0LG_1LE1LF_0RF1LC_1LA0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LF_0RD0RG_1RE1RF_0LF1RC_1RA0LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3495_10 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD0LG_1LE1LF_1RD1LC_1LA0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LF_0RD0RG_1RE1RF_1LD1RC_1RA0LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3495_11 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD0LG_1LE1RE_1LF1LC_1LA0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC1LF_0RD0RG_1RE1LE_1RF1RC_1RA0LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_3495_12 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD0RB_1RE0LA_0LB0LE_0RG---_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_3495_13 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD0RB_1RE0LA_0LB0LF_0RG---_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_3495_14 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD0RB_1RE0LA_0LB1LC_0RG---_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.
