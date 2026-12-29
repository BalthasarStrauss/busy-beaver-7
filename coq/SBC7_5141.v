(* SBC7_5141.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5141) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5141_00 : ~halts (TM_from_str "1RB0RC_0LC---_1RG1LD_0LE1LG_0RF0LB_1LB1RG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_1LG1RD_0RE1RG_0LF0RB_1RB1LG_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5141_01 : ~halts (TM_from_str "1RB0RC_0LC---_1RG1LD_0LE1RG_0RF0LB_1LB---_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_1LG1RD_0RE1LG_0LF0RB_1RB---_0LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5141_02 : ~halts (TM_from_str "1RB0RC_0LC---_1RG1LD_0LE1RG_0RF0LB_1LB1RG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_1LG1RD_0RE1LG_0LF0RB_1RB1LG_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5141_03 : ~halts (TM_from_str "1RB0RC_0LC---_1RG1LD_0LE1RG_0RF0LB_1LE1LB_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_1LG1RD_0RE1LG_0LF0RB_1RE1RB_0LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5141_04 : ~halts (TM_from_str "1RB0RC_0LC---_1RG1LD_0LE1RG_1RF0LB_1LF0LC_0RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_1LG1RD_0RE1LG_1LF0RB_1RF0RC_0LD0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5141_05 : ~halts (TM_from_str "1RB0RC_0LC---_1RG1LD_1RE0LF_1RA0RE_1LD0LF_1RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5141_06 : ~halts (TM_from_str "1RB0RC_0LC---_1RG1LD_1RE0LF_1RA0RE_1RB0LF_1RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5141_07 : ~halts (TM_from_str "1RB0RC_0LC0LA_0RD1RD_0RE1RF_1LF1RG_0LG---_1RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_5141_08 : ~halts (TM_from_str "1RB0RC_0LC0LA_1LD1RD_1LE0RF_1RD0LB_1RA0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RA_1RD1LD_1RE0LF_1LD0RB_1LA0LG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_5141_09 : ~halts (TM_from_str "1RB0RC_0LC0LA_1RE1LD_0LB0RB_0RF---_0RG0RB_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101000 d1a=1 *)
Lemma sbc7_5141_10 : ~halts (TM_from_str "1RB0RC_0LC0LA_1RE1LD_0LB0RB_0RF---_0RG1LA_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;1;0;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_5141_11 : ~halts (TM_from_str "1RB0RC_0LC0LA_1RE1LD_0LB0RB_0RF---_0RG1RE_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_5141_12 : ~halts (TM_from_str "1RB0RC_0LC0LA_1RE1LD_0LB1LE_0RF---_0RG0RB_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5141_13 : ~halts (TM_from_str "1RB0RC_0LC0LA_1RF0RD_0RE1LA_1LF1RG_0LG---_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5141_14 : ~halts (TM_from_str "1RB0RC_0LC0LB_1RE0LD_1RC0LG_0RF---_1LB0RA_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0RB_1LE0RD_1LC0RG_0LF---_1RB0LA_1LF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;0;0] 15000%N. Qed.
