(* SBC7_269.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 269) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_269_00 : ~halts (TM_from_str "1RB---_0LB1LC_0LD0RE_0RE0LF_1LF0RF_0LG1LA_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_0RD0LE_0LE0RF_1RF0LF_0RG1RA_1LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_269_01 : ~halts (TM_from_str "1RB---_0LB1LC_0LD0RE_1RE1LC_0RF0LA_1LC1RG_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_269_02 : ~halts (TM_from_str "1RB---_0LB1LC_1LD0RD_0LE0RD_1RF1LG_0RC0LD_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1RD0LD_0RE0LD_1LF1RG_0LC0RD_0RF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1001 d1a=- *)
Lemma sbc7_269_03 : ~halts (TM_from_str "1RB---_0LB1LC_1RD0LG_1RE0RD_1RF0RC_0RB0LB_1LB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_269_04 : ~halts (TM_from_str "1RB---_0LB1RC_1LD0RD_0LF1LE_0RC0LD_1RE1LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1LC_1RD0LD_0RF1RE_0LC0RD_1LE1RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_269_05 : ~halts (TM_from_str "1RB---_0LB1RC_1LD1RA_1LG1LE_1RF0LG_0LC0RE_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1LC_1RD1LA_1RG1RE_1LF0RG_0RC0LE_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_269_06 : ~halts (TM_from_str "1RB---_0LB1RC_1LD1RA_1LG1LE_1RF0LG_1RB0RE_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1LC_1RD1LA_1RG1RE_1LF0RG_1LB0LE_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_269_07 : ~halts (TM_from_str "1RB---_0LB1RC_1LD1RG_0LF0RE_0RC0LE_1RE0LE_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_269_08 : ~halts (TM_from_str "1RB---_0LB1RC_1RD0RE_1RE0RF_1LD0RB_1RA1LG_0LF1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_269_09 : ~halts (TM_from_str "1RB---_0LB1RC_1RD1RG_1LE0RC_1LF0LD_1LA1LF_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_269_10 : ~halts (TM_from_str "1RB---_0LC---_0LD0RD_1RE1LG_0RF0LC_1LC1RE_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC---_0RD0LD_1LE1RG_0LF0RC_1RC1LE_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_269_11 : ~halts (TM_from_str "1RB---_0LC---_0RF1RD_0LE0RC_1RC0LC_1LD1RG_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_269_12 : ~halts (TM_from_str "1RB---_0LC0LA_0RC1LD_0LE1RF_1RF1LG_0RG1LB_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_0LC1RD_0RE1LF_1LF1RG_0LG1RB_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_269_13 : ~halts (TM_from_str "1RB---_0LC0LA_1RE1LD_0LE1LB_0RF0LG_1LG0RG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_1LE1RD_0RE1RB_0LF0RG_1RG0LG_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_269_14 : ~halts (TM_from_str "1RB---_0LC0LC_0LE1RD_1LE0RG_1RA0LF_1LB1LG_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RC_0RE1LD_1RE0LG_1LA0RF_1RB1RG_1LD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
