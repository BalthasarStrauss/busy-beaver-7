(* SBC7_8473.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8473) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8473_00 : ~halts (TM_from_str "1RB1LE_0LC1LG_0LE1RD_1LE0LC_1RG0LF_1LD0RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RG_0RE1LD_1RE0RC_1LG0RF_1RD0LA_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8473_01 : ~halts (TM_from_str "1RB1LE_0LC1LG_0RF0LD_0LE0RE_1RC1LB_1LD1RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RG_0LF0RD_0RE0LE_1LC1RB_1RD1LC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8473_02 : ~halts (TM_from_str "1RB1LE_0LC1LG_1RE1LD_0LE0RA_0RF0LB_1LB0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RG_1LE1RD_0RE0LA_0LF0RB_1RB0LB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8473_03 : ~halts (TM_from_str "1RB1LE_0LC1LG_1RE1LD_0LE0RA_0RF0LB_1LB0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RG_1LE1RD_0RE0LA_0LF0RB_1RB0LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8473_04 : ~halts (TM_from_str "1RB1LE_0LC1LG_1RE1LD_0LE0RB_0RF0LB_1LB0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RG_1LE1RD_0RE0LB_0LF0RB_1RB0LB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8473_05 : ~halts (TM_from_str "1RB1LE_0LC1LG_1RE1LD_0LE0RF_0RF0LB_1LB0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RG_1LE1RD_0RE0LF_0LF0RB_1RB0LB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8473_06 : ~halts (TM_from_str "1RB1LE_0LC1LG_1RE1LD_0LE1LB_0RF0LB_1LB0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RG_1LE1RD_0RE1RB_0LF0RB_1RB0LB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8473_07 : ~halts (TM_from_str "1RB1LE_0LC1LG_1RE1LD_0LE1LG_0RF0LB_1LB0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RG_1LE1RD_0RE1RG_0LF0RB_1RB0LB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8473_08 : ~halts (TM_from_str "1RB1LE_0LC1LG_1RG1LD_0LE0RA_0RF0LB_1LB0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1RG_1LG1RD_0RE0LA_0LF0RB_1RB0LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_8473_09 : ~halts (TM_from_str "1RB1LE_0LC1RA_1LD0RD_1RE0LF_1LF0RF_0LG0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LA_1RD0LD_1LE0RF_1RF0LF_0RG0LA_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8473_10 : ~halts (TM_from_str "1RB1LE_0LC1RA_1RD1LB_0RE---_1LB1RF_0RG0LC_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8473_11 : ~halts (TM_from_str "1RB1LE_0LC1RA_1RD1LB_0RE---_1LG1RF_0RG0LC_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8473_12 : ~halts (TM_from_str "1RB1LE_0LC1RB_---1LD_1RA0LB_1RF1LE_1RD1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8473_13 : ~halts (TM_from_str "1RB1LE_0LC1RB_0RD1LD_0RE0RB_1LF1RC_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LB_0LD1RD_0LE0LB_1RF1LC_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8473_14 : ~halts (TM_from_str "1RB1LE_0LC1RB_0RF1RD_0RE0LF_1LF0RB_0LA1RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC1LB_0LF1LD_0LE0RF_1RF0LB_0RA1LG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
