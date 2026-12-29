(* SBC7_5161.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5161) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_5161_00 : ~halts (TM_from_str "1RB0RC_0LC0RD_1RB1RD_0RE1LF_1LF1RC_0LG---_1LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5161_01 : ~halts (TM_from_str "1RB0RC_0LC0RD_1RD0LD_1RE---_1LF0RF_0RB0LG_1LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5161_02 : ~halts (TM_from_str "1RB0RC_0LC0RD_1RD0LD_1RE---_1LF0RG_1LA0LF_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5161_03 : ~halts (TM_from_str "1RB0RC_0LC0RD_1RD0LD_1RE---_1LF0RG_1LA0LF_0RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5161_04 : ~halts (TM_from_str "1RB0RC_0LC0RD_1RD0LD_1RE---_1LF0RG_1LA0LF_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5161_05 : ~halts (TM_from_str "1RB0RC_0LC0RE_---0LD_1LE0LF_1LF1RG_1LA1RC_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LE_---0RD_1RE0RF_1RF1LG_1RA1LC_0LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5161_06 : ~halts (TM_from_str "1RB0RC_0LC0RE_---0RD_0LE1RA_1RF0LD_1LG0RF_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_5161_07 : ~halts (TM_from_str "1RB0RC_0LC0RE_0LE1RD_1LE1RF_1RA0LD_0RG---_1RB1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5161_08 : ~halts (TM_from_str "1RB0RC_0LC0RE_0LG1LD_0RB---_1RF1LB_1LG0RA_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LE_0RG1RD_0LB---_1LF1RB_1RG0LA_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5161_09 : ~halts (TM_from_str "1RB0RC_0LC0RE_0LG1RD_0LB---_1RF1LB_1LG0RA_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LE_0RG1LD_0RB---_1LF1RB_1RG0LA_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5161_10 : ~halts (TM_from_str "1RB0RC_0LC0RE_0RA1RD_1LE---_1LG0LF_0LE0LC_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5161_11 : ~halts (TM_from_str "1RB0RC_0LC0RE_1LD0RC_1LE---_1RF0LG_1RA0RF_0LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_5161_12 : ~halts (TM_from_str "1RB0RC_0LC0RE_1RA1LD_0RE1LF_1LD0LF_1LG---_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LE_1LA1RD_0LE1RF_1RD0RF_1RG---_1LA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_5161_13 : ~halts (TM_from_str "1RB0RC_0LC0RE_1RA1LD_0RE1LF_1RB0LF_1LG---_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LE_1LA1RD_0LE1RF_1LB0RF_1RG---_1LA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5161_14 : ~halts (TM_from_str "1RB0RC_0LC0RE_1RE1LD_1LB1RE_0RD0LF_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC0LE_1LE1RD_1RB1LE_0LD0RF_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
