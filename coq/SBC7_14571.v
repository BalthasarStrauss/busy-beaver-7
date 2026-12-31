(* SBC7_14571.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14571) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=011 *)
Lemma sbc7_14571_00 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LE1RD_0LB1LA_1RC1LF_0LG---_1LD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1RE1LD_0RB1RA_1LC1RF_0RG---_1RD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D G [1] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14571_01 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LF0LD_0RE---_0LC1LA_1RG1LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LE_1RF0RD_0LE---_0RC1RA_1LG1RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14571_02 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LF1RD_1RG0LE_0RC1RF_0LD---_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14571_03 : ~halts (TM_from_str "1RB0RB_1LC0RF_---0LD_0RE0LG_1LA1RE_0LA1RD_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14571_04 : ~halts (TM_from_str "1RB0RB_1LC0RF_1LE0LD_1LE---_1RA0LB_1RG1LA_1LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LF_1RE0RD_1RE---_1LA0RB_1LG1RA_1RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_14571_05 : ~halts (TM_from_str "1RB0RB_1LC0RF_1LE1LD_0LC1LG_0RB0LA_1RC0RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LF_1RE1RD_0RC1RG_0LB0RA_1LC0LD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C D [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14571_06 : ~halts (TM_from_str "1RB0RB_1LC0RF_1RF1LD_1LE0LG_0LB0LD_1RB1LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LF_1LF1RD_1RE0RG_0RB0RD_1LB1RA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14571_07 : ~halts (TM_from_str "1RB0RB_1LC0RF_1RF1LD_1LE1LG_0LB0LD_1RB1LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LF_1LF1RD_1RE1RG_0RB0RD_1LB1RA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14571_08 : ~halts (TM_from_str "1RB0RB_1LC0RG_0LE0LD_0LE---_1RF1LB_0RB0LA_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LG_0RE0RD_0RE---_1LF1RB_0LB0RA_0RE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14571_09 : ~halts (TM_from_str "1RB0RB_1LC0RG_0RB0LD_1LE---_1RF0LF_0LC1RG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LG_0LB0RD_1RE---_1LF0RF_0RC1LG_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14571_10 : ~halts (TM_from_str "1RB0RB_1LC0RG_1LF0LD_0RE---_0LC0RA_1RE1LE_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LG_1RF0RD_0LE---_0RC0LA_1LE1RE_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C F [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14571_11 : ~halts (TM_from_str "1RB0RB_1LC0RG_1LF1RD_---0LE_1LB0LC_1RA0RD_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LG_1RF1LD_---0RE_1RB0RC_1LA0LD_1RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14571_12 : ~halts (TM_from_str "1RB0RB_1LC0RG_1LF1RD_1RG0LE_0RA1LF_0LD---_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14571_13 : ~halts (TM_from_str "1RB0RB_1LC0RG_1RF0LD_1LE0RC_0LC0LE_0RA0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LG_1LF0RD_1RE0LC_0RC0RE_0LA0RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_14571_14 : ~halts (TM_from_str "1RB0RB_1LC1LB_0RG1LD_1LE---_1RF0LC_0LC0RA_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1RB_0LG1RD_1RE---_1LF0RC_0RC0LA_0RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
