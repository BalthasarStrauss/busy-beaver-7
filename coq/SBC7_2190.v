(* SBC7_2190.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2190) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2190_00 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD1LG_1LB0LB_1LD0RF_1RE1RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD1RG_1RB0RB_1RD0LF_1LE1LF_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2190_01 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD1LG_1RE0LB_1LD0RF_0RC1RD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD1RG_1LE0RB_1RD0LF_0LC1LD_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2190_02 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD1LG_1RE0LB_1LD0RF_0RC1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD1RG_1LE0RB_1RD0LF_0LC1LG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2190_03 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD1LG_1RE0LB_1LD0RF_1RE1RD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD1RG_1LE0RB_1RD0LF_1LE1LD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2190_04 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD1LG_1RE0LB_1LD0RF_1RE1RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD1RG_1LE0RB_1RD0LF_1LE1LD_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2190_05 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD1LG_1RE0LB_1LD0RF_1RE1RD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD1RG_1LE0RB_1RD0LF_1LE1LD_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2190_06 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD1LG_1RE0LB_1LD0RF_1RE1RD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD1RG_1LE0RB_1RD0LF_1LE1LD_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2190_07 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD1LG_1RE0LB_1LD0RF_1RE1RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD1RG_1LE0RB_1RD0LF_1LE1LF_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2190_08 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD1LG_1RE0LB_1LD0RF_1RE1RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD1RG_1LE0RB_1RD0LF_1LE1LF_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2190_09 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD1LG_1RE0LB_1LD0RF_1RE1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD1RG_1LE0RB_1RD0LF_1LE1LG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2190_10 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD1RF_0RE0LB_1RF0LG_1LD0RE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD1LF_0LE0RB_1LF0RG_1RD0LE_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2190_11 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD1RF_0RE0LB_1RF1LG_1LD0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD1LF_0LE0RB_1LF1RG_1RD0LE_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2190_12 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD1RF_0RE0LB_1RF1LG_1LD0RE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD1LF_0LE0RB_1LF1RG_1RD0LE_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2190_13 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD1RF_1RE0LB_1RF1LG_1LD0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD1LF_1LE0RB_1LF1RG_1RD0LE_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2190_14 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD1RF_1RE0LB_1RF1LG_1LD0RE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1RE_0RD1LF_1LE0RB_1LF1RG_1RD0LE_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
