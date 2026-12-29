(* SBC7_5605.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5605) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5605_00 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RA0LB_1RE1LG_1LF0RF_1RD0LB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5605_01 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RF1LD_1LE1RF_0LC1RG_0RD1LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RE_1LF1RD_1RE1LF_0RC1LG_0LD1RA_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5605_02 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RG1LD_0RB0LE_1LF---_1LC1RA_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5605_03 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RG1LD_0RB0RB_1LF---_1LC0LC_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5605_04 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RG1LD_0RB0RB_1LF---_1LC1RA_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5605_05 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RG1LD_0RB1LD_1LF---_1LC1RA_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5605_06 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RG1LD_1RE0LF_0RG1LA_1LB---_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5605_07 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RG1LD_1RE1RE_0RG0LF_---1LB_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_5605_08 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RG1RD_0RB1LD_1LF---_1LC1RA_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_5605_09 : ~halts (TM_from_str "1RB0RD_1LC0LF_0LD0LC_1RE1LB_0RB1RG_0RD---_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RF_0RD0RC_1LE1RB_0LB1LG_0LD---_0RG0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5605_10 : ~halts (TM_from_str "1RB0RD_1LC0LF_1LA0RD_0RE0LE_1LC1RF_0RC1RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5605_11 : ~halts (TM_from_str "1RB0RD_1LC0LF_1LA0RD_0RG0LE_1LC---_0RC1RD_1LC1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_5605_12 : ~halts (TM_from_str "1RB0RD_1LC0LF_1LD0LB_1RE1RC_0LF0RA_1LG0RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RF_1RD0RB_1LE1LC_0RF0LA_1RG0LG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [1;0;0;1;0;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_5605_13 : ~halts (TM_from_str "1RB0RD_1LC0LF_1LD0LB_1RE1RC_1RF0RA_0LB0RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RF_1RD0RB_1LE1LC_1LF0LA_0RB0LG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [1;0;0;1;0;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_5605_14 : ~halts (TM_from_str "1RB0RD_1LC0LF_1LD0RD_1RE0LB_1RF0RE_0RA0RG_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
