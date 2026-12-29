(* SBC7_3959.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3959) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3959_00 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RA0LD_1LE0LF_1LA0LG_1RC---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LA0RD_1RE0RF_1RA0RG_1LC---_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3959_01 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RA0LD_1LE0LF_1LC0LG_1RC---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LA0RD_1RE0RF_1RC0RG_1LC---_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3959_02 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RA0LD_1LE0LF_1LC0LG_1RC---_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LA0RD_1RE0RF_1RC0RG_1LC---_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3959_03 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RA0LD_1LE0RA_1LC0LG_1RC---_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LA0RD_1RE0LA_1RC0RG_1LC---_0RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3959_04 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RA0LD_1LE0RE_1RF1LC_0LC0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LA0RD_1RE0LE_1LF1RC_0RC0LG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3959_05 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RA0LD_1LE1LA_0LF0LG_1RC---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LA0RD_1RE1RA_0RF0RG_1LC---_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3959_06 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RA0LD_1LE1LA_0RA0LG_1RC---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LA0RD_1RE1RA_0LA0RG_1LC---_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3959_07 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RA0LD_1LE1LA_0RA0LG_1RE---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LA0RD_1RE1RA_0LA0RG_1LE---_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3959_08 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RA0LD_1LE1LA_1LA0LG_0RE---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LA0RD_1RE1RA_1RA0RG_0LE---_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3959_09 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RA0LD_1LE1LA_1LA0LG_1RC---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LA0RD_1RE1RA_1RA0RG_1LC---_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3959_10 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RA0LD_1LE1LA_1LB0LG_1RC---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LA0RD_1RE1RA_1RB0RG_1LC---_0RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3959_11 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RA0LD_1LE1LA_1LB0LG_1RC---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LA0RD_1RE1RA_1RB0RG_1LC---_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3959_12 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RA0LD_1LE1LA_1LC0LG_1RC---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LA0RD_1RE1RA_1RC0RG_1LC---_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3959_13 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RA0LD_1LE1LA_1LC0LG_1RC---_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LA0RD_1RE1RA_1RC0RG_1LC---_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3959_14 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RA0LD_1LE1LA_1RD0LG_1RC---_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LA_0LA0RD_1RE1RA_1LD0RG_1LC---_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
