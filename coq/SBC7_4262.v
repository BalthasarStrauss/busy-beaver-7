(* SBC7_4262.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4262) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_4262_00 : ~halts (TM_from_str "1RB0LG_0LC---_0LA1RD_0RE0RG_0RF0RD_1LB1RA_0LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_4262_01 : ~halts (TM_from_str "1RB0LG_0LC---_0LA1RD_0RE0RG_0RF0RD_1LB1RA_0LD1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=- *)
Lemma sbc7_4262_02 : ~halts (TM_from_str "1RB0LG_0LC---_0LA1RD_0RE0RG_0RF0RD_1LB1RA_1LC1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4262_03 : ~halts (TM_from_str "1RB0LG_0LC---_0LA1RD_0RE1LF_1RF0RA_1LA0LC_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_0RA1LD_0LE1RF_1LF0LA_1RA0RC_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_4262_04 : ~halts (TM_from_str "1RB0LG_0LC---_0LA1RD_1RE0RF_1LC1RB_1LC0RA_1LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_4262_05 : ~halts (TM_from_str "1RB0LG_0LC---_0LA1RD_1RE0RF_1LE1RD_1LC0RA_1LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4262_06 : ~halts (TM_from_str "1RB0LG_0LC---_0LD0LB_1LE1LF_0RF0LG_1LB1RG_0RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_0RD0RB_1RE1RF_0LF0RG_1RB1LG_0LE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4262_07 : ~halts (TM_from_str "1RB0LG_0LC---_0LD0LB_1LE1LF_0RF0RF_1LB1RG_0RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_0RD0RB_1RE1RF_0LF0LF_1RB1LG_0LE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4262_08 : ~halts (TM_from_str "1RB0LG_0LC---_0LD0LB_1LE1LF_0RF1LE_1LB1RG_0RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_0RD0RB_1RE1RF_0LF1RE_1RB1LG_0LE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4262_09 : ~halts (TM_from_str "1RB0LG_0LC---_0LD0LB_1LE1LF_0RF1RD_1LB1RG_0RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_0RD0RB_1RE1RF_0LF1LD_1RB1LG_0LE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_4262_10 : ~halts (TM_from_str "1RB0LG_0LC---_0LD0LB_1LE1LF_0RF1RG_1LB1LG_0RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_0RD0RB_1RE1RF_0LF1LG_1RB1RG_0LE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4262_11 : ~halts (TM_from_str "1RB0LG_0LC---_0LD0LB_1LE1LF_0RF1RG_1LB1RG_0RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_0RD0RB_1RE1RF_0LF1LG_1RB1LG_0LE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4262_12 : ~halts (TM_from_str "1RB0LG_0LC---_0LF0RD_0RE1LA_1LC0RC_1RD1LF_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_0RF0LD_0LE1RA_1RC0LC_1LD1RF_1RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_4262_13 : ~halts (TM_from_str "1RB0LG_0LC---_0LF0RD_1RE0LG_1RF1RD_1LD0RA_0RC1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4262_14 : ~halts (TM_from_str "1RB0LG_0LC---_0LF1RD_0RE0LA_1LC0RC_1RB1LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_0RF1LD_0LE0RA_1RC0LC_1LB1RE_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
