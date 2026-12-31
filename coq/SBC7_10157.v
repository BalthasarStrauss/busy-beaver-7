(* SBC7_10157.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10157) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10157_00 : ~halts (TM_from_str "1RB1LG_0LC0RG_1RB0RD_1LE---_0LF1LB_1RG0LA_1RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10157_01 : ~halts (TM_from_str "1RB1LG_0LC0RG_1RD0LD_0RE0LF_1LB1RC_0RA1LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10157_02 : ~halts (TM_from_str "1RB1LG_0LC0RG_1RF0LD_0LE---_0RF1LB_1LA0RB_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LG_1LF0RD_0RE---_0LF1RB_1RA0LB_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10157_03 : ~halts (TM_from_str "1RB1LG_0LC0RG_1RF0LD_0LE---_0RF1LB_1LA0RF_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LG_1LF0RD_0RE---_0LF1RB_1RA0LF_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10157_04 : ~halts (TM_from_str "1RB1LG_0LC0RG_1RF0LD_0RE1LB_1LB1RC_0RE1LA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10157_05 : ~halts (TM_from_str "1RB1LG_0LC0RG_1RG1LD_0LE0RA_1LF0LB_1LB0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LG_1LG1RD_0RE0LA_1RF0RB_1RB0LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10157_06 : ~halts (TM_from_str "1RB1LG_0LC1LA_0RF0LD_0LE0RD_1RC1LB_1LD0RD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RA_0LF0RD_0RE0LD_1LC1RB_1RD0LD_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10157_07 : ~halts (TM_from_str "1RB1LG_0LC1LA_0RF0LD_0LE0RD_1RC1LB_1LD0RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RA_0LF0RD_0RE0LD_1LC1RB_1RD0LD_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10157_08 : ~halts (TM_from_str "1RB1LG_0LC1LA_0RF0LD_0LE0RD_1RC1LB_1LD0RD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RA_0LF0RD_0RE0LD_1LC1RB_1RD0LD_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10157_09 : ~halts (TM_from_str "1RB1LG_0LC1LA_0RF0LD_0LE0RD_1RC1LB_1LD0RD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RA_0LF0RD_0RE0LD_1LC1RB_1RD0LD_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10157_10 : ~halts (TM_from_str "1RB1LG_0LC1LA_0RF0LD_0LE0RE_1RC1LB_1LD1LE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RA_0LF0RD_0RE0LE_1LC1RB_1RD1RE_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10157_11 : ~halts (TM_from_str "1RB1LG_0LC1LA_0RF0LD_0LE0RE_1RC1LB_1LD1LE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RA_0LF0RD_0RE0LE_1LC1RB_1RD1RE_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10157_12 : ~halts (TM_from_str "1RB1LG_0LC1LA_0RF0LD_0LE0RE_1RC1LB_1LD1RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RA_0LF0RD_0RE0LE_1LC1RB_1RD1LC_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10157_13 : ~halts (TM_from_str "1RB1LG_0LC1LA_0RF0LD_0LE0RE_1RC1LB_1LD1RC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RA_0LF0RD_0RE0LE_1LC1RB_1RD1LC_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10157_14 : ~halts (TM_from_str "1RB1LG_0LC1LA_0RF0LD_0LE0RE_1RC1LB_1LD1RC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RA_0LF0RD_0RE0LE_1LC1RB_1RD1LC_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
