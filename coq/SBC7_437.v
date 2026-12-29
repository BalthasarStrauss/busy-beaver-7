(* SBC7_437.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 437) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_437_00 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LA_0LE0LF_1LF1RB_1LG1LC_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RA_0RE0RF_1RF1LB_1RG1RC_0LB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_437_01 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LA_0RC0LF_1LF1RB_1LG1LC_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RA_0LC0RF_1RF1LB_1RG1RC_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_437_02 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LA_0RC0LF_1LF1RB_1LG1LC_0LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RA_0LC0RF_1RF1LB_1RG1RC_0RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_437_03 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LA_0RC0LF_1LF1RB_1LG1LC_0RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RA_0LC0RF_1RF1LB_1RG1RC_0LF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_437_04 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LA_0RC0LF_1LF1RB_1LG1LC_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RA_0LC0RF_1RF1LB_1RG1RC_1RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_437_05 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LA_0RC0LF_1LF1RB_1LG1LC_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RA_0LC0RF_1RF1LB_1RG1RC_1RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_437_06 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LA_0RC0LF_1LF1RB_1LG1LC_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RA_0LC0RF_1RF1LB_1RG1RC_1LF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_437_07 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LA_0RC0LF_1RF1RB_1LG1LF_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RA_0LC0RF_1LF1LB_1RG1RF_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_437_08 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LA_1RB0LF_1LF1RB_1LG1LC_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RA_1LB0RF_1RF1LB_1RG1RC_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_437_09 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LA_1RB0LF_1LF1RB_1LG1LC_0RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RA_1LB0RF_1RF1LB_1RG1RC_0LF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_437_10 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LA_1RB0LF_1LF1RB_1LG1LC_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RA_1LB0RF_1RF1LB_1RG1RC_1RA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_437_11 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LA_1RB0LF_1LF1RB_1LG1LC_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RA_1LB0RF_1RF1LB_1RG1RC_1RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_437_12 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LA_1RB0LF_1LF1RB_1LG1LC_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RA_1LB0RF_1RF1LB_1RG1RC_1RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_437_13 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RD_0RE1LF_1RC0LD_0LD1LG_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD1LD_0LE1RF_1LC0RD_0RD1RG_0RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_437_14 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1RE_1RE1LF_0RG1LF_0LD0LE_1RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
