(* SBC7_222.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 222) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_222_00 : ~halts (TM_from_str "1RB---_0LB0RC_0LD0LA_0LE1RF_1RC1LG_0RG0LC_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_0RD0RA_0RE1LF_1LC1RG_0LG0RC_1RD0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_222_01 : ~halts (TM_from_str "1RB---_0LB0RC_0LD0LA_0RE0LF_1LF0RF_0LG1RD_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_0RD0RA_0LE0RF_1RF0LF_0RG1LD_1LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_222_02 : ~halts (TM_from_str "1RB---_0LB0RC_0LD0LA_0RE0LF_1LF1RD_0LG0RG_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_0RD0RA_0LE0RF_1RF1LD_0RG0LG_1LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_222_03 : ~halts (TM_from_str "1RB---_0LB0RC_0LD0RA_1RE1LG_0RF0LC_1LC1RE_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_0RD0LA_1LE1RG_0LF0RC_1RC1LE_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_222_04 : ~halts (TM_from_str "1RB---_0LB0RC_1LD0RD_0LE1RF_1RF1LG_0RC0LD_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_1RD0LD_0RE1LF_1LF1RG_0LC0RD_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_222_05 : ~halts (TM_from_str "1RB---_0LB0RC_1LD1RF_1LE0RG_1RB0RG_0RD1RA_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_222_06 : ~halts (TM_from_str "1RB---_0LB0RC_1LD1RG_0LE0RF_1RF0LF_0RC0LA_0RD1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_222_07 : ~halts (TM_from_str "1RB---_0LB0RC_1LD1RG_0LE0RF_1RF0LF_0RC0LF_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_222_08 : ~halts (TM_from_str "1RB---_0LB0RC_1RD0LE_1LC1RB_1LF0RC_1LC0LG_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_1LD0RE_1RC1LB_1RF0LC_1RC0RG_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_222_09 : ~halts (TM_from_str "1RB---_0LB0RC_1RD0LE_1LC1RB_1LF1RB_1LC0LG_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_1LD0RE_1RC1LB_1RF1LB_1RC0RG_0RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_222_10 : ~halts (TM_from_str "1RB---_0LB0RC_1RD0LE_1LE1RE_0RC1LF_0LE1LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_1LD0RE_1RE1LE_0LC1RF_0RE1RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_222_11 : ~halts (TM_from_str "1RB---_0LB0RC_1RD0LG_1LE1RB_0RC0LF_1LC1LA_0LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_1LD0RG_1RE1LB_0LC0RF_1RC1RA_0RE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_222_12 : ~halts (TM_from_str "1RB---_0LB0RC_1RD0LG_1LE1RB_1RB0LF_1LC1LA_0LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_1LD0RG_1RE1LB_1LB0RF_1RC1RA_0RE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_222_13 : ~halts (TM_from_str "1RB---_0LB0RC_1RD0LG_1LE1RB_1RC0LF_1LC1LA_0LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_1LD0RG_1RE1LB_1LC0RF_1RC1RA_0RE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_222_14 : ~halts (TM_from_str "1RB---_0LB0RC_1RD1LE_0RE0LB_1LF0LA_0LC1RG_0LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_1LD1RE_0LE0RB_1RF0RA_0RC1LG_0RG0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
