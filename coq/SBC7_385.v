(* SBC7_385.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 385) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_385_00 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1RE_0LE0RF_1RA1LF_0LD0LG_1RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_385_01 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1RE_0LE0RF_1RA1LF_0LD0LG_1RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_385_02 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1RE_0LE0RF_1RA1LF_0LD0LG_1RG0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_385_03 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1RE_0LE0RF_1RG1LF_0LD1RD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1001 d1a=- *)
Lemma sbc7_385_04 : ~halts (TM_from_str "1RB---_0RC0RB_0LC1LD_1RE0LG_1RF0RE_1RB0RD_1LC0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_385_05 : ~halts (TM_from_str "1RB---_0RC0RB_0LD0RG_1RE0LF_1LD0RA_1LD0LC_1RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_385_06 : ~halts (TM_from_str "1RB---_0RC0RB_0LD0RG_1RE1LA_1LF0LC_1RC0LE_1RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_385_07 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1LA_1RE0LF_1LD0RB_1LG0RA_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LB_0RD1RA_1LE0RF_1RD0LB_1RG0LA_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_385_08 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1LA_1RE0LF_1LD0RB_1LG0RD_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LB_0RD1RA_1LE0RF_1RD0LB_1RG0LD_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_385_09 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1LA_1RE0LF_1LD0RB_1LG1LE_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LB_0RD1RA_1LE0RF_1RD0LB_1RG1RE_0LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_385_10 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1LA_1RE0LF_1LD0RB_1LG1LE_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LB_0RD1RA_1LE0RF_1RD0LB_1RG1RE_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_385_11 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1LA_1RE0LG_1LF0LC_0RC0LG_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LB_0RD1RA_1LE0RG_1RF0RC_0LC0RG_1RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_385_12 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1LA_1RE0LG_1LF0LC_1RB0LG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LB_0RD1RA_1LE0RG_1RF0RC_1LB0RG_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_385_13 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1LA_1RE0LG_1LF0LC_1RB0LG_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LB_0RD1RA_1LE0RG_1RF0RC_1LB0RG_1RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_385_14 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1LA_1RE0LG_1LF0LC_1RB0LG_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LB_0RD1RA_1LE0RG_1RF0RC_1LB0RG_1RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.
