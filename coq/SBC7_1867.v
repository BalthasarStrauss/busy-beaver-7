(* SBC7_1867.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1867) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_1867_00 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RD1LB_0RE0RD_1RA1RC_0RG1LF_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1867_01 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RD1LB_0RE1LC_1RA1RC_---0RG_0LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1867_02 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RD1LB_0RE1LD_1RA1RC_---0RG_0LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1867_03 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RD1LB_0RE1LF_1RA1RC_---0RG_0LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1867_04 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RD1LB_0RE1LG_1RA1RC_---0LC_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1867_05 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RD1LB_0RE1LG_1RA1RC_---0LC_0RG0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_1867_06 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RE1LD_0LB0LG_1LF0RA_0RE1RE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=111 *)
Lemma sbc7_1867_07 : ~halts (TM_from_str "1RB0LC_0LC1RF_1RG1LD_0RD0LE_1LA0RC_1RE---_0LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=111110 d1a=1 *)
Lemma sbc7_1867_08 : ~halts (TM_from_str "1RB0LC_0LC1RG_0RA1RD_1LE0RC_---1LF_0LG1LD_1RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;1;0] [1;1;1;1;1;0] [0;1;1;0;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1867_09 : ~halts (TM_from_str "1RB0LC_0LC1RG_1LA0LD_0RE1RF_0RF0RA_1LB---_1RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1867_10 : ~halts (TM_from_str "1RB0LC_0LC1RG_1LC1LD_0LE0LA_1LF0RA_0RB---_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LG_1RC1RD_0RE0RA_1RF0LA_0LB---_0LC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1867_11 : ~halts (TM_from_str "1RB0LC_0LC1RG_1LC1LD_0LE0LA_1LF0RA_0RE---_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LG_1RC1RD_0RE0RA_1RF0LA_0LE---_0LC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1867_12 : ~halts (TM_from_str "1RB0LC_0LC1RG_1LC1LD_0LE0LA_1LF0RA_0RG---_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LG_1RC1RD_0RE0RA_1RF0LA_0LG---_0LC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1867_13 : ~halts (TM_from_str "1RB0LC_0LC1RG_1LC1LD_0LE0LA_1LF0RE_0RB---_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LG_1RC1RD_0RE0RA_1RF0LE_0LB---_0LC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1867_14 : ~halts (TM_from_str "1RB0LC_0LC1RG_1LC1LD_1LE0LA_1LF0RB_0RE---_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LG_1RC1RD_1RE0RA_1RF0LB_0LE---_0LC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
