(* SBC7_285.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 285) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=010 d1=011 d1a=- *)
Lemma sbc7_285_00 : ~halts (TM_from_str "1RB---_0LC1RG_1RF1LD_0RE0LE_0LG0LC_0RD1RA_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LG_1LF1RD_0LE0RE_0RG0RC_0LD1LA_1RC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010 d1=011 d1a=- *)
Lemma sbc7_285_01 : ~halts (TM_from_str "1RB---_0LC1RG_1RF1LD_0RE0LE_0LG0LC_0RD1RE_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LG_1LF1RD_0LE0RE_0RG0RC_0LD1LE_1RC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_285_02 : ~halts (TM_from_str "1RB---_0LC1RG_1RG1LD_0LE0LG_0RF0LB_1LB0RB_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LG_1LG1RD_0RE0RG_0LF0RB_1RB0LB_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_285_03 : ~halts (TM_from_str "1RB---_0LC1RG_1RG1LD_0LE0LG_0RF0LB_1LB0RB_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LG_1LG1RD_0RE0RG_0LF0RB_1RB0LB_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_285_04 : ~halts (TM_from_str "1RB---_0LC1RG_1RG1LD_0LE1LA_0RF0LB_1LB0RB_0RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LG_1LG1RD_0RE1RA_0LF0RB_1RB0LB_0LF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_285_05 : ~halts (TM_from_str "1RB---_0RC---_0LD0LE_1RE0LG_0RF0LE_1LC1RD_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC---_0RD0RE_1LE0RG_0LF0RE_1RC1LD_1RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_285_06 : ~halts (TM_from_str "1RB---_0RC---_0RD0RB_1RE1RA_0LF0LF_1RB1LG_0LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_285_07 : ~halts (TM_from_str "1RB---_0RC---_0RD0RB_1RE1RA_0LF0LF_1RB1LG_0LE1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_285_08 : ~halts (TM_from_str "1RB---_0RC---_0RD0RB_1RE1RA_0LF0LF_1RB1LG_0LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_285_09 : ~halts (TM_from_str "1RB---_0RC---_0RD0RB_1RE1RA_0LF0LG_1RB1LG_0LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_285_10 : ~halts (TM_from_str "1RB---_0RC---_0RD0RB_1RE1RA_0LF0LG_1RB1LG_0LE1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_285_11 : ~halts (TM_from_str "1RB---_0RC---_0RD0RB_1RE1RA_0LF0RG_1RB1LG_0LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_285_12 : ~halts (TM_from_str "1RB---_0RC---_0RD0RB_1RE1RA_0LF0RG_1RB1LG_0LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_285_13 : ~halts (TM_from_str "1RB---_0RC---_1LD0RF_0LE1RF_0RF1LC_0LA0LG_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC---_1RD0LF_0RE1LF_0LF1RC_0RA0RG_0LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_285_14 : ~halts (TM_from_str "1RB---_0RC---_1LD0RF_0LE1RF_1RB1LC_0LA0LG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC---_1RD0LF_0RE1LF_1LB1RC_0RA0RG_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
