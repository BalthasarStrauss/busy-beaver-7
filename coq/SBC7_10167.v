(* SBC7_10167.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10167) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10167_00 : ~halts (TM_from_str "1RB1LG_0LC1RE_---1RD_0RE1LF_1RF0LF_0LA0LB_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LE_---1LD_0LE1RF_1LF0RF_0RA0RB_1RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10167_01 : ~halts (TM_from_str "1RB1LG_0LC1RE_0LA1RD_0LB---_0RF0LC_1LC0RC_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LE_0RA1LD_0RB---_0LF0RC_1RC0LC_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10167_02 : ~halts (TM_from_str "1RB1LG_0LC1RE_0LA1RD_0LB---_0RF0RD_1LC0RC_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LE_0RA1LD_0RB---_0LF0LD_1RC0LC_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10167_03 : ~halts (TM_from_str "1RB1LG_0LC1RE_0LA1RD_0LB---_0RF0RD_1LC0RC_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LE_0RA1LD_0RB---_0LF0LD_1RC0LC_0RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10167_04 : ~halts (TM_from_str "1RB1LG_0LC1RE_0RE1LD_1RB1RG_1RF0RB_1LG1RC_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10167_05 : ~halts (TM_from_str "1RB1LG_0LC1RE_0RG1RD_0LB---_0RF0LD_1LG1RC_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10167_06 : ~halts (TM_from_str "1RB1LG_0LC1RE_0RG1RD_0LB---_0RF0LF_1LG1RC_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10167_07 : ~halts (TM_from_str "1RB1LG_0LC1RE_1LA0RD_0RB0LD_0LE0RF_1RC---_0RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10167_08 : ~halts (TM_from_str "1RB1LG_0LC1RE_1LA0RD_0RB0LD_0LF---_1RC0RF_0RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10167_09 : ~halts (TM_from_str "1RB1LG_0LC1RE_1LA0RD_0RB0LD_1LE0RF_---1RC_0RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10167_10 : ~halts (TM_from_str "1RB1LG_0LC1RE_1LA0RD_0RB0LD_1LF---_---0RG_0RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10167_11 : ~halts (TM_from_str "1RB1LG_0LC1RE_1LA0RD_0RB0LF_1LF---_0RB0RG_0RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10167_12 : ~halts (TM_from_str "1RB1LG_0LC1RE_1LF1RD_0LB1RF_0RC0LF_0LA---_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LE_1RF1LD_0RB1LF_0LC0RF_0RA---_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10167_13 : ~halts (TM_from_str "1RB1LG_0LC1RF_---1RD_0RE0LF_1LF1RB_0LA---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LF_---1LD_0LE0RF_1RF1LB_0RA---_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10167_14 : ~halts (TM_from_str "1RB1LG_0LC1RF_0LF1RD_0RE0RB_1LF1RB_0LA---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LF_0RF1LD_0LE0LB_1RF1LB_0RA---_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
