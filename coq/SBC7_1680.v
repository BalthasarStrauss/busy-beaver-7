(* SBC7_1680.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1680) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=110011 d1a=1 *)
Lemma sbc7_1680_00 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RD0LC_0LE0RG_1RF1LD_1RA---_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;0;1;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1680_01 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RD0LD_1LB0RE_1RF0RC_1LA0RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LG_1LD0RD_1RB0LE_1LF0LC_1RA0LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1680_02 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RD0LD_1LB0RE_1RF0RE_1LA0RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LG_1LD0RD_1RB0LE_1LF0LE_1RA0LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_1680_03 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE0LD_0LE0RD_1RF1LC_0RA0RF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_1680_04 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE0LD_0LE0RF_1RF1LC_0RA0RF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_1680_05 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE0LD_0LE1RF_1RF1LC_0RA0RF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1680_06 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE0LD_1LB0RC_1LA0RF_1RE0RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LG_1LE0RD_1RB0LC_1RA0LF_1LE0LC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1680_07 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE0LD_1LB0RC_1LA0RF_1RE0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LG_1LE0RD_1RB0LC_1RA0LF_1LE0LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1680_08 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE0LD_1LB0RC_1LF0RE_1RC0LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LG_1LE0RD_1RB0LC_1RF0LE_1LC0RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1680_09 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE0LD_1LB0RC_1RF0RE_1LA0RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LG_1LE0RD_1RB0LC_1LF0LE_1RA0LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1680_10 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE0LD_1LB0RE_1RF0RE_1LA0RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LG_1LE0RD_1RB0LE_1LF0LE_1RA0LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1680_11 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE0LD_1LB0RF_1LA0RF_1RE0RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LG_1LE0RD_1RB0LF_1RA0LF_1LE0LC_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1680_12 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE0LD_1LB0RF_1LA0RF_1RE0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LG_1LE0RD_1RB0LF_1RA0LF_1LE0LF_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_1680_13 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE0LD_1LB1RF_1LB0RD_0LF0RC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LG_1LE0RD_1RB1LF_1RB0LD_0RF0LC_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_1680_14 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE1LD_0LB0LB_1LF0RF_0RB---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.
