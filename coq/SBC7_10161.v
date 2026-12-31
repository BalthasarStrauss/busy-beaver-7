(* SBC7_10161.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10161) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10161_00 : ~halts (TM_from_str "1RB1LG_0LC1LD_1RE1LA_0RA0LE_0RF0LB_1LB0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RD_1LE1RA_0LA0RE_0LF0RB_1RB0LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10161_01 : ~halts (TM_from_str "1RB1LG_0LC1LD_1RE1LA_0RF0LE_0RF0LB_1LB0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RD_1LE1RA_0LF0RE_0LF0RB_1RB0LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10161_02 : ~halts (TM_from_str "1RB1LG_0LC1LD_1RE1LA_0RF0LE_0RF0LB_1LB0RB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RD_1LE1RA_0LF0RE_0LF0RB_1RB0LB_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10161_03 : ~halts (TM_from_str "1RB1LG_0LC1LD_1RE1LA_0RF0LE_0RF0LB_1LB0RB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RD_1LE1RA_0LF0RE_0LF0RB_1RB0LB_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10161_04 : ~halts (TM_from_str "1RB1LG_0LC1LD_1RG1LA_0RF0LE_0RF0LB_1LB0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RD_1LG1RA_0LF0RE_0LF0RB_1RB0LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_10161_05 : ~halts (TM_from_str "1RB1LG_0LC1LE_---1LD_1RE1RG_1RF0LB_0RA1LF_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10161_06 : ~halts (TM_from_str "1RB1LG_0LC1LE_0LA1RD_0RE0LF_1LF0RC_0LA---_0LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RE_0RA1LD_0LE0RF_1RF0LC_0RA---_0RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10161_07 : ~halts (TM_from_str "1RB1LG_0LC1LE_0LF0RD_0RE1LB_1LC1RC_1LA0RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RE_0RF0LD_0LE1RB_1RC1LC_1RA0LF_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10161_08 : ~halts (TM_from_str "1RB1LG_0LC1LE_1LA0RD_1RE0LC_0RF0LD_0LC1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RE_1RA0LD_1LE0RC_0LF0RD_0RC1LF_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10161_09 : ~halts (TM_from_str "1RB1LG_0LC1LE_1LD0LC_1LA1LB_1RF0RB_1LC0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RE_1RD0RC_1RA1RB_1LF0LB_1RC0LE_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_10161_10 : ~halts (TM_from_str "1RB1LG_0LC1LE_1LD1LC_0RB0LA_1RF0RD_1LD0RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RE_1RD1RC_0LB0RA_1LF0LD_1RD0LE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_10161_11 : ~halts (TM_from_str "1RB1LG_0LC1LE_1LD1LC_0RB0LA_1RF0RD_1LD0RE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RE_1RD1RC_0LB0RA_1LF0LD_1RD0LE_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_10161_12 : ~halts (TM_from_str "1RB1LG_0LC1LE_1LD1LC_0RB0LA_1RF0RD_1LD0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RE_1RD1RC_0LB0RA_1LF0LD_1RD0LE_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_10161_13 : ~halts (TM_from_str "1RB1LG_0LC1LE_1LD1LC_0RB0LA_1RF0RD_1LD0RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RE_1RD1RC_0LB0RA_1LF0LD_1RD0LE_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_10161_14 : ~halts (TM_from_str "1RB1LG_0LC1LE_1LD1LC_0RB0LA_1RF0RD_1LD0RE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RE_1RD1RC_0LB0RA_1LF0LD_1RD0LE_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
