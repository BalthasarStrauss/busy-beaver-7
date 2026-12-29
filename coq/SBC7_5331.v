(* SBC7_5331.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5331) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_5331_00 : ~halts (TM_from_str "1RB0RC_1LC1RG_1LE0LD_1LE---_1RF0LB_1LA0RB_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LG_1RE0RD_1RE---_1LF0RB_1RA0LB_0RG0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5331_01 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RA1RD_1LB0RE_0LF0LD_0LG---_1RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5331_02 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RA1RD_1LE0RE_0LF0LD_0LG---_1RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_5331_03 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RA1RD_1LF0LE_1RC0LC_0RD0LD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_5331_04 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RA1RD_1LF0LE_1RC1LF_1RF0LD_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_5331_05 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RC0LD_1LE1LC_1RF0RA_1RA1RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_5331_06 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RD0LB_0RE0RD_1RF1RC_1RA1LF_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_5331_07 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RE1LD_1RA0LF_1RA0RE_1LC0LF_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_5331_08 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RF0LD_1LE1LB_0RD0LB_---0RA_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LG_1LF0RD_1RE1RB_0LD0RB_---0LA_1RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_5331_09 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RF0LD_1LE1RG_0LC0LB_0RA0LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LG_1LF0RD_1RE1LG_0RC0RB_0LA0RC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5331_10 : ~halts (TM_from_str "1RB0RC_1RC---_0LD0RE_0LG0LE_0RF1LE_1RA1RG_1RE1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5331_11 : ~halts (TM_from_str "1RB0RC_1RC---_0LD0RF_1RF0LE_0RG1LC_0RG1LA_1LC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5331_12 : ~halts (TM_from_str "1RB0RC_1RC---_0LD0RG_1RG0LE_0RF1RC_1LC1RD_0RF1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_5331_13 : ~halts (TM_from_str "1RB0RC_1RC---_0LD1RG_1RB1LE_0LF0LF_1LC0RB_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_5331_14 : ~halts (TM_from_str "1RB0RC_1RC---_0LD1RG_1RB1LE_0LF0RD_1LC0RB_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
