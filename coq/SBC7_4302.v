(* SBC7_4302.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4302) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4302_00 : ~halts (TM_from_str "1RB0LG_0LC1LA_0RF0LD_0LE0RE_1RC1LB_1LD1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_0LF0RD_0RE0LE_1LC1RB_1RD1RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4302_01 : ~halts (TM_from_str "1RB0LG_0LC1LA_0RF0LD_0LE0RE_1RC1LB_1LD1RC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_0LF0RD_0RE0LE_1LC1RB_1RD1LC_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4302_02 : ~halts (TM_from_str "1RB0LG_0LC1LA_0RF0LD_0LE0RE_1RC1LB_1LD1RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_0LF0RD_0RE0LE_1LC1RB_1RD1LC_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4302_03 : ~halts (TM_from_str "1RB0LG_0LC1LA_0RF0LD_0LE0RE_1RC1LB_1LD1RC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_0LF0RD_0RE0LE_1LC1RB_1RD1LC_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4302_04 : ~halts (TM_from_str "1RB0LG_0LC1LA_0RF0LD_0LE0RE_1RC1LB_1LD1RC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_0LF0RD_0RE0LE_1LC1RB_1RD1LC_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4302_05 : ~halts (TM_from_str "1RB0LG_0LC1LA_0RF0LD_0LE0RG_1RC1LB_1LD1LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_0LF0RD_0RE0LG_1LC1RB_1RD1RE_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4302_06 : ~halts (TM_from_str "1RB0LG_0LC1LA_0RF0LD_0LE0RG_1RC1LB_1LD1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_0LF0RD_0RE0LG_1LC1RB_1RD1RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4302_07 : ~halts (TM_from_str "1RB0LG_0LC1LA_0RF0LD_0LE0RG_1RC1LB_1LD1RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_0LF0RD_0RE0LG_1LC1RB_1RD1LC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4302_08 : ~halts (TM_from_str "1RB0LG_0LC1LA_0RF0LD_0LE0RG_1RC1LB_1LD1RC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_0LF0RD_0RE0LG_1LC1RB_1RD1LC_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4302_09 : ~halts (TM_from_str "1RB0LG_0LC1LA_0RF0LD_0LE1LA_1RC1LB_1LD0RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_0LF0RD_0RE1RA_1LC1RB_1RD0LD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4302_10 : ~halts (TM_from_str "1RB0LG_0LC1LA_0RF0LD_0LE1LC_1RC1LB_1LD0RD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_0LF0RD_0RE1RC_1LC1RB_1RD0LD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4302_11 : ~halts (TM_from_str "1RB0LG_0LC1LA_0RF0LD_0LE1LC_1RC1LB_1LD0RD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_0LF0RD_0RE1RC_1LC1RB_1RD0LD_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4302_12 : ~halts (TM_from_str "1RB0LG_0LC1LA_0RF0LD_0LE1LC_1RC1LB_1LD0RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_0LF0RD_0RE1RC_1LC1RB_1RD0LD_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4302_13 : ~halts (TM_from_str "1RB0LG_0LC1LA_0RF0LD_0LE1RC_1RC1LB_1LD0RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_0LF0RD_0RE1LC_1LC1RB_1RD0LD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4302_14 : ~halts (TM_from_str "1RB0LG_0LC1LA_0RF0LD_0LE1RC_1RC1LB_1LD0RD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_0LF0RD_0RE1LC_1LC1RB_1RD0LD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
