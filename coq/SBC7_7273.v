(* SBC7_7273.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7273) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7273_00 : ~halts (TM_from_str "1RB1LB_0RC0LE_1LD0RA_1LE---_0LF0LD_0LG0LC_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RE_1RD0LA_1RE---_0RF0RD_0RG0RC_1RB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7273_01 : ~halts (TM_from_str "1RB1LB_0RC0LE_1LD0RA_1LE---_0LF0LD_0LG0LC_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RE_1RD0LA_1RE---_0RF0RD_0RG0RC_1LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7273_02 : ~halts (TM_from_str "1RB1LB_0RC0LE_1LD0RA_1LE---_0LF0LD_1LG0LC_1RF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RE_1RD0LA_1RE---_0RF0RD_1RG0RC_1LF1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7273_03 : ~halts (TM_from_str "1RB1LB_0RC0LE_1LD0RA_1LE---_0LF0LD_1RB0LG_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RE_1RD0LA_1RE---_0RF0RD_1LB0RG_1RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1001 *)
Lemma sbc7_7273_04 : ~halts (TM_from_str "1RB1LB_0RC0LE_1LD0RA_1LE0LD_0LF1RD_1RB0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RE_1RD0LA_1RE0RD_0RF1LD_1LB0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7273_05 : ~halts (TM_from_str "1RB1LB_0RC0LE_1LD0RG_1RB0RB_---1LF_1RC1LA_1RD0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_7273_06 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD0LA_0RE0RB_0RF1LG_1LA---_1RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_7273_07 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD0LA_0RE0RB_0RF1LG_1LA---_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_7273_08 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD0LA_0RE0RB_1RF1LG_0LE---_1RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_7273_09 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD0LA_0RE0RB_1RF1LG_0LE---_1RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_7273_10 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD0LC_1LB1LE_0LA1RF_0RB1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_7273_11 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD0LC_1LB1RF_0LA1RG_0RA---_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_7273_12 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD0LC_1LB1RF_0LA1RG_0RA---_1LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_7273_13 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD0LC_1LB1RF_0LA1RG_1LE---_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_7273_14 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD0LC_1LE1RG_0LA1RF_0RB1LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.
