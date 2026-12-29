(* SBC7_164.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 164) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_164_00 : ~halts (TM_from_str "1RB---_0LB0RC_1RD1LG_0RE0LF_1LF0LA_0LC0RC_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_1LD1RG_0LE0RF_1RF0RA_0RC0LC_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_164_01 : ~halts (TM_from_str "1RB---_0LB0RC_1RD1LG_0RE0LF_1LF1RD_0LC0RC_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_1LD1RG_0LE0RF_1RF1LD_0RC0LC_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_164_02 : ~halts (TM_from_str "1RB---_0LB0RC_1RD1LG_0RE0LF_1LF1RD_0LC1RB_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0LC_1LD1RG_0LE0RF_1RF1LD_0RC1LB_0RD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_164_03 : ~halts (TM_from_str "1RB---_0LB1LC_0LD0RE_0RE0LF_1LF0RF_0LG1LA_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_0RD0LE_0LE0RF_1RF0LF_0RG1RA_1LD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_164_04 : ~halts (TM_from_str "1RB---_0LB1LC_0LD0RE_1LE0RA_0LF1RG_1RA1RB_0RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_164_05 : ~halts (TM_from_str "1RB---_0LB1LC_0LD0RE_1RE1LC_0RF0LA_1LC1RG_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_164_06 : ~halts (TM_from_str "1RB---_0LB1LC_0LD0RE_1RE1RB_0RF0LA_1LC1RG_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_164_07 : ~halts (TM_from_str "1RB---_0LB1LC_0LD0RE_1RE1RB_0RF0LA_1LC1RG_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_164_08 : ~halts (TM_from_str "1RB---_0LB1LC_0LD0RE_1RE1RB_0RF0LF_1LC1RG_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_164_09 : ~halts (TM_from_str "1RB---_0LB1LC_0LD1LC_1RD1RE_0RF0RG_1RA0LA_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_164_10 : ~halts (TM_from_str "1RB---_0LB1LC_0RD0LG_1LE0RE_0LF0RC_1RC1LA_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_0LD0RG_1RE0LE_0RF0LC_1LC1RA_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_164_11 : ~halts (TM_from_str "1RB---_0LB1LC_1LA0RD_1LF1RE_0RD1RB_0LG0LF_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1RA0LD_1RF1LE_0LD1LB_0RG0RF_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_164_12 : ~halts (TM_from_str "1RB---_0LB1LC_1LD0RD_0LE1LF_1RF1LG_0RC0LD_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1RD0LD_0RE1RF_1LF1RG_0LC0RD_0RF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_164_13 : ~halts (TM_from_str "1RB---_0LB1LC_1LD1RF_0LE0RE_1RF1LG_0RC0LD_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1RD1LF_0RE0LE_1LF1RG_0LC0RD_0RF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_164_14 : ~halts (TM_from_str "1RB---_0LB1LC_1LD1RF_1LE0RA_1RB0LF_0LD0RG_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB1RC_1RD1LF_1RE0LA_1LB0RF_0RD0LG_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.
