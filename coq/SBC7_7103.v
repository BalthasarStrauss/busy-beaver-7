(* SBC7_7103.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7103) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_7103_00 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LD0LD_0LE0LF_1LF0RF_0RA0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RD0RD_0RE0RF_1RF0LF_0LA0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_7103_01 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LD0LD_0LE0LF_1LF1LA_0RA0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RD0RD_0RE0RF_1RF1RA_0LA0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_7103_02 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LD0LD_0LE0LF_1LF1LG_0RA0LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RD0RD_0RE0RF_1RF1RG_0LA0RB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_7103_03 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LD0LD_0LE0LF_1LF1LG_0RA0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RD0RD_0RE0RF_1RF1RG_0LA0RB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_7103_04 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LD0LD_0LE0LF_1RD1LF_0RA0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RD0RD_0RE0RF_1LD1RF_0LA0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7103_05 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LD0LD_0LE0LG_1LF0LD_0RA1LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RD0RD_0RE0RG_1RF0RD_0LA1RC_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_7103_06 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LD0LD_0LE0LG_1LF0RD_0RA0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RD0RD_0RE0RG_1RF0LD_0LA0RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_7103_07 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LD0LD_0LE0LG_1LF0RF_0RA0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RD0RD_0RE0RG_1RF0LF_0LA0RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_7103_08 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LD0LD_0LE0LG_1LF0RG_0RA0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RD0RD_0RE0RG_1RF0LG_0LA0RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_7103_09 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LD0LD_0LE0LG_1LF1LA_0RA0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RD0RD_0RE0RG_1RF1RA_0LA0RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100110 d1=100100 d1a=1001 *)
Lemma sbc7_7103_10 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LD0LD_0LE0LG_1RD1LF_0RA0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RD0RD_0RE0RG_1LD1RF_0LA0RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7103_11 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LD0LD_0LE0RA_1LF0LG_0RA1LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RD0RD_0RE0LA_1RF0RG_0LA1RC_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7103_12 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LD0LD_0LE0RA_1LF0LG_0RA1LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RD0RD_0RE0LA_1RF0RG_0LA1RC_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7103_13 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LD0LD_0LE0RB_1LF0LG_0RA0LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RD0RD_0RE0LB_1RF0RG_0LA0RB_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7103_14 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LD0LD_0LE0RB_1LF0RD_0RA0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_0RD0RD_0RE0LB_1RF0LD_0LA0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.
