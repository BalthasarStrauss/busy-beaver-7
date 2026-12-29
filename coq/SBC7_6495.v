(* SBC7_6495.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6495) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6495_00 : ~halts (TM_from_str "1RB0RG_0LC---_0RE0LD_1RC1LG_0RF0RC_1RA1RD_0LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6495_01 : ~halts (TM_from_str "1RB0RG_0LC---_0RE0LD_1RC1LG_0RF0RC_1RA1RD_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6495_02 : ~halts (TM_from_str "1RB0RG_0LC---_0RE0LD_1RC1LG_0RF0RC_1RA1RD_0LA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6495_03 : ~halts (TM_from_str "1RB0RG_0LC---_0RE0LD_1RC1LG_0RF0RC_1RA1RD_0LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6495_04 : ~halts (TM_from_str "1RB0RG_0LC---_0RE0LD_1RC1LG_0RF0RC_1RA1RD_0LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6495_05 : ~halts (TM_from_str "1RB0RG_0LC---_0RF0LD_0LE1RA_1RC0LC_1LD1RF_1RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6495_06 : ~halts (TM_from_str "1RB0RG_0LC---_0RF0LD_1LE0RA_1RF0LA_1RG0RC_1LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6495_07 : ~halts (TM_from_str "1RB0RG_0LC---_0RF1LD_0LE0RA_1RC0LG_1LD1RE_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_6495_08 : ~halts (TM_from_str "1RB0RG_0LC---_1LD0LC_0LE1LC_1RF1RC_1RG1RA_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_6495_09 : ~halts (TM_from_str "1RB0RG_0LC---_1LD0LC_1RE0LG_1LC0RF_1RD0RB_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_1RD0RC_1LE0RG_1RC0LF_1LD0LB_0LC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6495_10 : ~halts (TM_from_str "1RB0RG_0LC---_1LD0LC_1RE1LC_0LG0RF_1RC1RA_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6495_11 : ~halts (TM_from_str "1RB0RG_0LC---_1LD0LC_1RE1LC_1LB0RF_1RC1RA_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C F G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_6495_12 : ~halts (TM_from_str "1RB0RG_0LC---_1LD1LC_0LE0LC_1RF0LA_0RA0LD_1RF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_1RD1RC_0RE0RC_1LF0RA_0LA0RD_1LF1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_6495_13 : ~halts (TM_from_str "1RB0RG_0LC---_1LD1LC_0LE0LE_1RF0LA_1RA0RB_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_1RD1RC_0RE0RE_1LF0RA_1LA0LB_1LF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_6495_14 : ~halts (TM_from_str "1RB0RG_0LC---_1LD1LC_0LE0LE_1RF0LA_1RA1LD_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_1RD1RC_0RE0RE_1LF0RA_1LA1RD_1LF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
