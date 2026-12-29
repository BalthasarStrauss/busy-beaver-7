(* SBC7_4614.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4614) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_4614_00 : ~halts (TM_from_str "1RB0RA_0RC0LF_0RD0LA_1LE1RB_0LF---_1LG1LE_0RG1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_4614_01 : ~halts (TM_from_str "1RB0RA_0RC0LF_0RD0LA_1LE1RB_0LF---_1LG1LE_1RC1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4614_02 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LD0RA_0RD1LE_1LF---_0LG0LE_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RF_1RD0LA_0LD1RE_1RF---_0RG0RE_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4614_03 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LD0RA_0RE---_1LF1LE_0LG0LE_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RF_1RD0LA_0LE---_1RF1RE_0RG0RE_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110101 d1=110010 d1a=11 *)
Lemma sbc7_4614_04 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LD0RE_1LE0LC_1RA1LF_0LG1LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RF_1RD0LE_1RE0RC_1LA1RF_0RG1RB_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;0;1;0] [1;0;0;1;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=100101 d1a=1 *)
Lemma sbc7_4614_05 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LD0RE_1LE0LC_1RA1LF_1LG1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RF_1RD0LE_1RE0RC_1LA1RF_1RG1RB_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110101 d1=110010 d1a=11 *)
Lemma sbc7_4614_06 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LD0RE_1LE0LG_1RA1LF_0LC1LB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RF_1RD0LE_1RE0RG_1LA1RF_0RC1RB_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;0;1;0] [1;0;0;1;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=100101 d1a=1 *)
Lemma sbc7_4614_07 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LD0RE_1LE0LG_1RA1LF_0LC1LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RF_1RD0LE_1RE0RG_1LA1RF_0RC1RB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=100101 d1a=1 *)
Lemma sbc7_4614_08 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LD0RE_1LE0LG_1RA1LF_0LC1LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RF_1RD0LE_1RE0RG_1LA1RF_0RC1RB_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=100101 d1a=1 *)
Lemma sbc7_4614_09 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LD0RE_1LE0LG_1RA1LF_0LG1LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RF_1RD0LE_1RE0RG_1LA1RF_0RG1RB_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=100101 d1a=1 *)
Lemma sbc7_4614_10 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LD0RE_1LE0RE_1RA1LF_0LG1LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RF_1RD0LE_1RE0LE_1LA1RF_0RG1RB_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=100101 d1a=1 *)
Lemma sbc7_4614_11 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LD0RE_1LE1LB_1RA1LF_0LG1LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RF_1RD0LE_1RE1RB_1LA1RF_0RG1RB_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=100101 d1a=1 *)
Lemma sbc7_4614_12 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LD0RE_1LE1LG_1RA1LF_0LC1LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RF_1RD0LE_1RE1RG_1LA1RF_0RC1RB_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=100101 d1a=1 *)
Lemma sbc7_4614_13 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LD0RE_1LE1LG_1RA1LF_0LC1LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RF_1RD0LE_1RE1RG_1LA1RF_0RC1RB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101011 d1=100101 d1a=1 *)
Lemma sbc7_4614_14 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LD0RE_1LE1RE_1RA1LF_0LG1LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RF_1RD0LE_1RE1LE_1LA1RF_0RG1RB_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;1] 15000%N. Qed.
