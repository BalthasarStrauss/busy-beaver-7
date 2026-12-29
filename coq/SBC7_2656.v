(* SBC7_2656.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2656) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2656_00 : ~halts (TM_from_str "1RB0LD_0RC1LA_1RD1LF_1LE1RG_1LB0LE_0LG---_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RA_1LD1RF_1RE1LG_1RB0RE_0RG---_0LC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=011001 d1a=01 *)
Lemma sbc7_2656_01 : ~halts (TM_from_str "1RB0LD_0RC1LA_1RD1RE_1LC1LG_0RG0RF_1LC---_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RA_1LD1LE_1RC1RG_0LG0LF_1RC---_0RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;0;0;1] [0;1;1;0;0;1] [1;0;1;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=011001 d1a=01 *)
Lemma sbc7_2656_02 : ~halts (TM_from_str "1RB0LD_0RC1LA_1RD1RE_1LC1LG_0RG1RF_1LG---_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RA_1LD1LE_1RC1RG_0LG1LF_1RG---_0RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E A D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;0;0;1] [0;1;1;0;0;1] [1;0;1;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2656_03 : ~halts (TM_from_str "1RB0LD_0RC1LB_0LD1LE_1LA---_1RF0RE_0RA1RG_0LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2656_04 : ~halts (TM_from_str "1RB0LD_0RC1LB_0RD1LG_1LE1LA_1LF---_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2656_05 : ~halts (TM_from_str "1RB0LD_0RC1LB_1LA0LD_0LE---_1LF0RF_0RG0LC_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RB_1RA0RD_0RE---_1RF0LF_0LG0RC_1LE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2656_06 : ~halts (TM_from_str "1RB0LD_0RC1LB_1LD0RF_0LE0RF_1LG1LF_0LA1RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RB_1RD0LF_0RE0LF_1RG1RF_0RA1LB_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2656_07 : ~halts (TM_from_str "1RB0LD_0RC1LB_1LD0RF_0LE1LB_1LG1LF_0LA1RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RB_1RD0LF_0RE1RB_1RG1RF_0RA1LB_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2656_08 : ~halts (TM_from_str "1RB0LD_0RC1LB_1LD0RF_0LE1RB_1LG1LF_0LA1RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RB_1RD0LF_0RE1LB_1RG1RF_0RA1LB_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2656_09 : ~halts (TM_from_str "1RB0LD_0RC1LB_1LD0RF_0LE1RG_1LG1LF_0LA1RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RB_1RD0LF_0RE1LG_1RG1RF_0RA1LB_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2656_10 : ~halts (TM_from_str "1RB0LD_0RC1LB_1RD1LE_1LA---_1RF0RE_0RA1RG_0LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2656_11 : ~halts (TM_from_str "1RB0LD_0RC1LB_1RD1LE_1LA0RE_1RF---_0RA1RG_0LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2656_12 : ~halts (TM_from_str "1RB0LD_0RC1LB_1RD1LE_1LA0RG_1RF0RF_1RA1RE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2656_13 : ~halts (TM_from_str "1RB0LD_0RC1LB_1RD1LF_1RE1LA_0LD---_1RG0RG_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2656_14 : ~halts (TM_from_str "1RB0LD_0RC1LB_1RD1LG_0RE1LA_1LF---_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
