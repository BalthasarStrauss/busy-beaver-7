(* SBC7_18919.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18919) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18919_00 : ~halts (TM_from_str "1RB0RC_1LC1LA_0LD0LB_1LE0RG_0LF1LB_0RG---_1RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RA_0RD0RB_1RE0LG_0RF1RB_0LG---_1LD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18919_01 : ~halts (TM_from_str "1RB0RC_1LC1LA_0LD0LB_1LE0RG_0LF1LB_1RC---_1RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RA_0RD0RB_1RE0LG_0RF1RB_1LC---_1LD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18919_02 : ~halts (TM_from_str "1RB0RC_1LC1LA_0LD0LB_1LE0RG_1LF1LB_0RD---_1RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RA_0RD0RB_1RE0LG_1RF1RB_0LD---_1LD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18919_03 : ~halts (TM_from_str "1RB0RC_1LC1LA_1RD0LB_1LC0RE_1RF0LD_1RA0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18919_04 : ~halts (TM_from_str "1RB0RC_1LC1LC_0RG0LD_1RE0LE_0RF0LA_1LA1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101110 d1=001110 d1a=- *)
Lemma sbc7_18919_05 : ~halts (TM_from_str "1RB0RC_1LC1LD_0RD0LB_0LA1RE_1RF0RD_---1RG_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D G [0] [0] [1;0;1] [0] [1;0;1;1;1;0] [0;0;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101110 d1=001110 d1a=- *)
Lemma sbc7_18919_06 : ~halts (TM_from_str "1RB0RC_1LC1LD_0RD0LB_0LA1RE_1RF0RD_---1RG_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D G [0] [0] [1;0;1] [0] [1;0;1;1;1;0] [0;0;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101110 d1=001110 d1a=- *)
Lemma sbc7_18919_07 : ~halts (TM_from_str "1RB0RC_1LC1LD_0RD0LB_0LA1RE_1RF0RD_---1RG_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D G [0] [0] [1;0;1] [0] [1;0;1;1;1;0] [0;0;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18919_08 : ~halts (TM_from_str "1RB0RC_1LC1LD_0RF1RB_1RC1LE_0LD1LC_---1RG_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18919_09 : ~halts (TM_from_str "1RB0RC_1LC1LE_0LG1RD_0RB0LE_0RA0LF_0LG---_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RE_0RG1LD_0LB0RE_0LA0RF_0RG---_1LD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_18919_10 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RF1RD_1LE1LA_1LB0LD_---1RG_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A C [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_18919_11 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RF1RD_1LE1LA_1LB0LD_---1RG_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A C [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18919_12 : ~halts (TM_from_str "1RB0RC_1LC1LG_0LF1RD_0RB0LE_---0LC_1RD1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RG_0RF1LD_0LB0RE_---0RC_1LD1RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18919_13 : ~halts (TM_from_str "1RB0RC_1LC1LG_0LF1RD_0RB0LE_0LC0LC_1RE1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RG_0RF1LD_0LB0RE_0RC0RC_1LE1RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18919_14 : ~halts (TM_from_str "1RB0RC_1LC1LG_0LF1RD_0RB0LE_0LF0LE_1RD1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RG_0RF1LD_0LB0RE_0RF0RE_1LD1RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
