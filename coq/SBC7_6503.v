(* SBC7_6503.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6503) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_6503_00 : ~halts (TM_from_str "1RB0RG_0LC---_1RF0LD_1RE0LA_0RF0LF_1LG0RA_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010 d1=011 d1a=- *)
Lemma sbc7_6503_01 : ~halts (TM_from_str "1RB0RG_0LC---_1RF1LD_1LE0LA_0RF1LC_1RG1RA_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0011 d1a=001 *)
Lemma sbc7_6503_02 : ~halts (TM_from_str "1RB0RG_0LC---_1RF1RD_1LE0RF_1LF0LE_1RA0LD_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_1LF1LD_1RE0LF_1RF0RE_1LA0RD_1LC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6503_03 : ~halts (TM_from_str "1RB0RG_0LC---_1RG0LD_0LE1LG_1LF1LB_0RG1LA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_1LG0RD_0RE1RG_1RF1RB_0LG1RA_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6503_04 : ~halts (TM_from_str "1RB0RG_0LC---_1RG0LD_0LE1LG_1RF1LB_0RG1LA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_1LG0RD_0RE1RG_1LF1RB_0LG1RA_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6503_05 : ~halts (TM_from_str "1RB0RG_0LC---_1RG1LD_0LE0RA_1LF0LB_1LB1RG_0RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_1LG1RD_0RE0LA_1RF0RB_1RB1LG_0LF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6503_06 : ~halts (TM_from_str "1RB0RG_0LC---_1RG1LD_0LE0RA_1LF0LB_1LB1RG_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_1LG1RD_0RE0LA_1RF0RB_1RB1LG_0LF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_6503_07 : ~halts (TM_from_str "1RB0RG_0LC---_1RG1LD_0LE1LC_0RF0RD_1LB0RA_1RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_6503_08 : ~halts (TM_from_str "1RB0RG_0LC---_1RG1LD_0LE1RE_0RF0RD_1LB0RA_1RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6503_09 : ~halts (TM_from_str "1RB0RG_0LC0LA_0LD0LD_1RE1LB_0RF---_1RG0RE_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_6503_10 : ~halts (TM_from_str "1RB0RG_0LC0LA_0LD0RB_1RE1LB_0RF---_1RG0RE_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6503_11 : ~halts (TM_from_str "1RB0RG_0LC0LA_0LF1LD_0RE---_1LA0RC_1RD1LE_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RA_0RF1RD_0LE---_1RA0LC_1LD1RE_1RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_6503_12 : ~halts (TM_from_str "1RB0RG_0LC0LA_0RD1LC_1RF0LE_1LB0RD_0LA1RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6503_13 : ~halts (TM_from_str "1RB0RG_0LC0LA_0RF1RD_0RE1LA_1LF1RC_0LA0RD_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=111 d1a=- *)
Lemma sbc7_6503_14 : ~halts (TM_from_str "1RB0RG_0LC0LA_1LE1LD_1LB---_1LF0RA_1RE1LD_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RA_1RE1RD_1RB---_1RF0LA_1LE1RD_0LA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [1;1;1] [0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
