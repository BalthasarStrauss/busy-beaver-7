(* SBC7_5502.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5502) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5502_00 : ~halts (TM_from_str "1RB0RD_0LC---_0LD0RB_1RE1LG_0RF0LA_1LC1RE_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_0RD0LB_1LE1RG_0LF0RA_1RC1LE_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5502_01 : ~halts (TM_from_str "1RB0RD_0LC---_0LD0RC_1LE1RG_1LF0LE_1RA0LD_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_0RD0LC_1RE1LG_1RF0RE_1LA0RD_0RG0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_5502_02 : ~halts (TM_from_str "1RB0RD_0LC---_0LD1LB_1RE1LG_0RF0LA_0RG0LB_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_0RD1RB_1LE1RG_0LF0RA_0LG0RB_1RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_5502_03 : ~halts (TM_from_str "1RB0RD_0LC---_0LD1LC_1RE0LA_0RF0LF_1RA0RG_1RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5502_04 : ~halts (TM_from_str "1RB0RD_0LC---_0LF1RD_0RE0RB_1LC1RF_0RG1LC_0LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_5502_05 : ~halts (TM_from_str "1RB0RD_0LC---_0LF1RD_1LC1RE_1RC1RG_0LE0LA_0RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5502_06 : ~halts (TM_from_str "1RB0RD_0LC---_0LG0RD_1RE0LB_0RF0LA_1LC1LD_1RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_0RG0LD_1LE0RB_0LF0RA_1RC1RD_1LE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5502_07 : ~halts (TM_from_str "1RB0RD_0LC---_0LG1RD_0RE0RB_0RF0LA_1LC1RG_1RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5502_08 : ~halts (TM_from_str "1RB0RD_0LC---_0RD0LD_1LE1RG_1LF0RC_1RA0RC_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5502_09 : ~halts (TM_from_str "1RB0RD_0LC---_0RD0LD_1RE1LG_1RF0LA_1LC0LA_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_0LD0RD_1LE1RG_1LF0RA_1RC0RA_0RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5502_10 : ~halts (TM_from_str "1RB0RD_0LC---_0RD1LC_1RE0LE_1LF0RG_1RA1LC_0RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5502_11 : ~halts (TM_from_str "1RB0RD_0LC---_0RE0LD_1RE1LG_1RF0LA_1LC0LA_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_0LE0RD_1LE1RG_1LF0RA_1RC0RA_0RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5502_12 : ~halts (TM_from_str "1RB0RD_0LC---_0RF0LD_1LE0RA_1RF0LA_1RG0RC_1LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5502_13 : ~halts (TM_from_str "1RB0RD_0LC---_0RF0LD_1LE0RA_1RF0LA_1RG0RC_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5502_14 : ~halts (TM_from_str "1RB0RD_0LC---_0RF1RD_0LE0RC_1RC0LC_1LD1RG_1LG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
