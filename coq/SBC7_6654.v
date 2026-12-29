(* SBC7_6654.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6654) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6654_00 : ~halts (TM_from_str "1RB0RG_1LC---_1LD1LC_1RE0LC_1RF0RF_1RA1RD_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=011101 d1=011001 d1a=1 *)
Lemma sbc7_6654_01 : ~halts (TM_from_str "1RB0RG_1LC---_1LD1LD_1LE0LB_0RF0LC_0LD1LG_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1RD1RD_1RE0RB_0LF0RC_0RD1RG_1LA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat G C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;1;0;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6654_02 : ~halts (TM_from_str "1RB0RG_1LC---_1LE1RD_1RG0RE_0LF0RA_1RG0LG_0RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6654_03 : ~halts (TM_from_str "1RB0RG_1LC---_1LE1RD_1RG1RE_0LF0RA_1RG0LG_0RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_6654_04 : ~halts (TM_from_str "1RB0RG_1LC---_1LF0LD_0RE0RG_0LC0LB_1RA1LE_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1RF0RD_0LE0LG_0RC0RB_1LA1RE_1LD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_6654_05 : ~halts (TM_from_str "1RB0RG_1LC---_1LF0RD_1RA0LE_0LF0RD_1LD1LF_0RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1RF0LD_1LA0RE_0RF0LD_1RD1RF_0LD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6654_06 : ~halts (TM_from_str "1RB0RG_1LC---_1LF1RD_1RE0LE_0RC1LF_0LD0RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6654_07 : ~halts (TM_from_str "1RB0RG_1LC---_1LG1RD_0LE0LD_1LF1LB_0RG1LA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1RG1LD_0RE0RD_1RF1RB_0LG1RA_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6654_08 : ~halts (TM_from_str "1RB0RG_1LC---_1LG1RD_0LE0LD_1RF1LB_0RG1LA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1RG1LD_0RE0RD_1LF1RB_0LG1RA_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6654_09 : ~halts (TM_from_str "1RB0RG_1LC---_1RA0LD_0LE0RC_0RF0LB_1LB1RG_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1LA0RD_0RE0LC_0LF0RB_1RB1LG_1RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6654_10 : ~halts (TM_from_str "1RB0RG_1LC---_1RA0LD_0LE0RG_0RF0LB_1LB1RG_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1LA0RD_0RE0LG_0LF0RB_1RB1LG_1RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6654_11 : ~halts (TM_from_str "1RB0RG_1LC---_1RA0LD_1RE0LA_0RF1LA_0LA1RD_0LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6654_12 : ~halts (TM_from_str "1RB0RG_1LC---_1RA0LD_1RE0LA_0RF1LA_1RC1RD_0LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6654_13 : ~halts (TM_from_str "1RB0RG_1LC---_1RA0LD_1RE0LA_0RF1LA_1RC1RD_1LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6654_14 : ~halts (TM_from_str "1RB0RG_1LC---_1RA1RD_1LF0LE_1RG1LD_0LE1RE_1RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.
