(* SBC7_10378.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10378) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10378_00 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LE0LD_0LC0RE_0RF0LA_1RB1LF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RE0RD_0RC0LE_0LF0RA_1LB1RF_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10378_01 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LE0LD_0LC0RF_0RF0LA_1RB1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RE0RD_0RC0LF_0LF0RA_1LB1RA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10378_02 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LE0LD_0LC0RF_0RF0LA_1RB1LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RE0RD_0RC0LF_0LF0RA_1LB1RA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10378_03 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LE0LD_0LC0RF_0RF0LA_1RB1LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RE0RD_0RC0LF_0LF0RA_1LB1RA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10378_04 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LE0LD_0LC0RF_0RF0LA_1RB1LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RE0RD_0RC0LF_0LF0RA_1LB1RA_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10378_05 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LE0LD_0LC0RF_0RF0LA_1RB1LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RE0RD_0RC0LF_0LF0RA_1LB1RF_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10378_06 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LE0LD_0LC0RF_0RF0LA_1RB1LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RE0RD_0RC0LF_0LF0RA_1LB1RF_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10378_07 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LE0LD_0LC0RF_0RF0LA_1RB1LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RE0RD_0RC0LF_0LF0RA_1LB1RF_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10378_08 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LE0LD_0LC0RF_0RF0LA_1RB1LF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RE0RD_0RC0LF_0LF0RA_1LB1RF_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10378_09 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LE0LD_0LC1LG_0RF0LA_1RB1LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RE0RD_0RC1RG_0LF0RA_1LB1RF_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_10378_10 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LE1LD_0LC0RG_1LF0RF_0RA0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RE1RD_0RC0LG_1RF0LF_0LA0RD_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10378_11 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LE1RD_0RA1LE_1RF0LC_0LF1RA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10378_12 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LE1RD_0RA1LE_1RF0LC_1RB0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_10378_13 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LF0LD_1LA---_1RE0RF_1RB0LG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RF0RD_1RA---_1LE0LF_1LB0RG_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_10378_14 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LF0LD_1LA---_1RE0RF_1RB0LG_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RF0RD_1RA---_1LE0LF_1LB0RG_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
