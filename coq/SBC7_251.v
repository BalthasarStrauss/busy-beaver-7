(* SBC7_251.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 251) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_251_00 : ~halts (TM_from_str "1RB---_0LC1RA_1LG1LD_0LE0RG_0RF0LB_1LB1RE_1LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LA_1RG1RD_0RE0LG_0LF0RB_1RB1LE_1RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_251_01 : ~halts (TM_from_str "1RB---_0LC1RA_1LG1LD_0LE0RG_0RF0LB_1LB1RE_1LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LA_1RG1RD_0RE0LG_0LF0RB_1RB1LE_1RE1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_251_02 : ~halts (TM_from_str "1RB---_0LC1RA_1RD0LD_0RE0LD_1LF1RG_0LC0RD_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_251_03 : ~halts (TM_from_str "1RB---_0LC1RA_1RD0LD_0RE1RB_1LB1RF_0RG1LD_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_251_04 : ~halts (TM_from_str "1RB---_0LC1RA_1RD0LD_0RE1RB_1LF1RG_0LC0RD_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_251_05 : ~halts (TM_from_str "1RB---_0LC1RA_1RD0LD_0RE1RB_1LF1RG_0LC0RD_0RF1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_251_06 : ~halts (TM_from_str "1RB---_0LC1RA_1RE1LD_0LC0RE_0RF0LF_1LB1RG_0RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_251_07 : ~halts (TM_from_str "1RB---_0LC1RA_1RE1LD_0LC0RE_0RF0LF_1LD1RG_0RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_251_08 : ~halts (TM_from_str "1RB---_0LC1RA_1RE1LD_0LE0LG_0RF0LB_1LB1RE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LA_1LE1RD_0RE0RG_0LF0RB_1RB1LE_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_251_09 : ~halts (TM_from_str "1RB---_0LC1RA_1RF0LD_1LE0RC_1LC1LB_0RG0RD_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LA_1LF0RD_1RE0LC_1RC1RB_0LG0LD_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_251_10 : ~halts (TM_from_str "1RB---_0LC1RA_1RF1LD_0LE1LE_1LC0LB_0RG0RF_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LA_1LF1RD_0RE1RE_1RC0RB_0LG0LF_1RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_251_11 : ~halts (TM_from_str "1RB---_0LC1RA_1RF1LD_1LE0RG_0LC0LB_0RG1RE_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LA_1LF1RD_1RE0LG_0RC0RB_0LG1LE_1RB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_251_12 : ~halts (TM_from_str "1RB---_0LC1RB_0LE0LD_1RE1LC_1RF1RA_1RG1RF_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_251_13 : ~halts (TM_from_str "1RB---_0LC1RB_0LE0RD_1RE0LG_1LF1LB_0LA1LG_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LB_0RE0LD_1LE0RG_1RF1RB_0RA1RG_1RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_251_14 : ~halts (TM_from_str "1RB---_0LC1RB_0LG0LD_0RE0LA_0RF0RD_1LB1RG_1RD1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
