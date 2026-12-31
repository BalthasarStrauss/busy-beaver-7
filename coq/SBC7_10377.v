(* SBC7_10377.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10377) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10377_00 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LE0LD_0LC0RA_0RF0LA_1RB1LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RE0RD_0RC0LA_0LF0RA_1LB1RF_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10377_01 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LE0LD_0LC0RA_0RF0LA_1RB1LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RE0RD_0RC0LA_0LF0RA_1LB1RF_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10377_02 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LE0LD_0LC0RA_0RF0LA_1RB1LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RE0RD_0RC0LA_0LF0RA_1LB1RF_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10377_03 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LE0LD_0LC0RA_0RF0LA_1RB1LF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RE0RD_0RC0LA_0LF0RA_1LB1RF_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10377_04 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LE0LD_0LC0RA_1LF0LA_0RD1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RE0RD_0RC0LA_1RF0RA_0LD1LE_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10377_05 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LE0LD_0LC0RA_1RF0LA_0LD0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RE0RD_0RC0LA_1LF0RA_0RD0LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10377_06 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LE0LD_0LC0RA_1RF0LA_0LD0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RE0RD_0RC0LA_1LF0RA_0RD0LE_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10377_07 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LE0LD_0LC0RA_1RF0LA_0LD0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RE0RD_0RC0LA_1LF0RA_0RD0LE_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10377_08 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LE0LD_0LC0RE_0RF0LA_1RB1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RE0RD_0RC0LE_0LF0RA_1LB1RA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10377_09 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LE0LD_0LC0RE_0RF0LA_1RB1LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RE0RD_0RC0LE_0LF0RA_1LB1RA_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10377_10 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LE0LD_0LC0RE_0RF0LA_1RB1LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RE0RD_0RC0LE_0LF0RA_1LB1RA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10377_11 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LE0LD_0LC0RE_0RF0LA_1RB1LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RE0RD_0RC0LE_0LF0RA_1LB1RA_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10377_12 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LE0LD_0LC0RE_0RF0LA_1RB1LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RE0RD_0RC0LE_0LF0RA_1LB1RF_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10377_13 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LE0LD_0LC0RE_0RF0LA_1RB1LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RE0RD_0RC0LE_0LF0RA_1LB1RF_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10377_14 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LE0LD_0LC0RE_0RF0LA_1RB1LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LE_1RE0RD_0RC0LE_0LF0RA_1LB1RF_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
