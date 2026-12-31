(* SBC7_8469.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8469) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8469_00 : ~halts (TM_from_str "1RB1LE_0LC0RG_1RE1LD_0LE0RA_0RF0LG_1LG0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LG_1LE1RD_0RE0LA_0LF0RG_1RG0LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8469_01 : ~halts (TM_from_str "1RB1LE_0LC0RG_1RE1LD_1LB1RE_0RD0LF_0LB0RC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LG_1LE1RD_1RB1LE_0LD0RF_0RB0LC_---1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8469_02 : ~halts (TM_from_str "1RB1LE_0LC0RG_1RE1LD_1LB1RE_0RD1LF_0LB0RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LG_1LE1RD_1RB1LE_0LD1RF_0RB0LA_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8469_03 : ~halts (TM_from_str "1RB1LE_0LC0RG_1RG1LD_0LE1RA_1LF0LB_1LB0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LG_1LG1RD_0RE1LA_1RF0RB_1RB0LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8469_04 : ~halts (TM_from_str "1RB1LE_0LC0RG_1RG1RD_1LE1RF_0LC1RF_0RB0LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_8469_05 : ~halts (TM_from_str "1RB1LE_0LC1LA_0RD1LD_1LA0RG_0LF0RC_1RC0LB_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RA_0LD1RD_1RA0LG_0RF0LC_1LC0RB_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [1;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_8469_06 : ~halts (TM_from_str "1RB1LE_0LC1LA_0RD1LD_1LA0RG_0LF1LA_1RC0LB_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RA_0LD1RD_1RA0LG_0RF1RA_1LC0RB_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [1;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8469_07 : ~halts (TM_from_str "1RB1LE_0LC1LA_0RF0LD_0LE0RG_1RC1LB_1LD0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RA_0LF0RD_0RE0LG_1LC1RB_1RD0LD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8469_08 : ~halts (TM_from_str "1RB1LE_0LC1LA_0RF0LD_0LE0RG_1RC1LB_1LG0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RA_0LF0RD_0RE0LG_1LC1RB_1RG0LD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8469_09 : ~halts (TM_from_str "1RB1LE_0LC1LA_0RF0LD_0LE1RG_1RC1LB_1LD0RD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RA_0LF0RD_0RE1LG_1LC1RB_1RD0LD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8469_10 : ~halts (TM_from_str "1RB1LE_0LC1LA_0RF0LD_0LE1RG_1RC1LB_1LD0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RA_0LF0RD_0RE1LG_1LC1RB_1RD0LD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8469_11 : ~halts (TM_from_str "1RB1LE_0LC1LA_0RG0LD_1LE---_1RF0LB_1LC0RF_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RA_0LG0RD_1RE---_1LF0RB_1RC0LF_1RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8469_12 : ~halts (TM_from_str "1RB1LE_0LC1LA_0RG0LD_1LE---_1RF0LB_1LC0RF_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RA_0LG0RD_1RE---_1LF0RB_1RC0LF_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8469_13 : ~halts (TM_from_str "1RB1LE_0LC1LA_1LE0LD_0LE---_1RF1LB_0RG0RF_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RA_1RE0RD_0RE---_1LF1RB_0LG0LF_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8469_14 : ~halts (TM_from_str "1RB1LE_0LC1LB_0RD1LD_0RE0RB_1LF1RC_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RB_0LD1RD_0LE0LB_1RF1LC_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
