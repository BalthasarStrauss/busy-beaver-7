(* SBC7_14861.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14861) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14861_00 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1RF_0LA1RE_0LC0LA_1RG---_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14861_01 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1RF_0LA1RF_0LC---_1RG0LA_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14861_02 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1RF_0LA1RG_0LC---_0RD0RE_0LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14861_03 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1RF_0LA1RG_0LC---_0RD0RE_0LB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14861_04 : ~halts (TM_from_str "1RB0RE_0RC0RB_1RD1RA_0RE0LF_1LC---_0RC1LG_0LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14861_05 : ~halts (TM_from_str "1RB0RE_0RC0RB_1RD1RA_1LC0LF_1LC---_0RC1LG_0LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14861_06 : ~halts (TM_from_str "1RB0RE_0RC0RC_0LD---_1RE0LE_0RF0LC_1LC1RG_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14861_07 : ~halts (TM_from_str "1RB0RE_0RC0RC_0LD---_1RE0LE_0RF0LC_1LC1RG_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14861_08 : ~halts (TM_from_str "1RB0RE_0RC0RC_0LD---_1RE0LE_0RF0LC_1LC1RG_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14861_09 : ~halts (TM_from_str "1RB0RE_0RC0RC_0LD---_1RE1LE_0RF0LE_1LC1RG_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14861_10 : ~halts (TM_from_str "1RB0RE_0RC0RC_0LD---_1RE1LE_0RF0LE_1LC1RG_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_14861_11 : ~halts (TM_from_str "1RB0RE_0RC0RC_0LD---_1RE1LE_0RF0LE_1LC1RG_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14861_12 : ~halts (TM_from_str "1RB0RE_0RC0RC_0LD1RA_1RE1LF_1LC1LB_0LG0RA_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14861_13 : ~halts (TM_from_str "1RB0RE_0RC0RC_1LD0RD_1LA0RG_0LG0LF_1LC---_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LC_1RD0LD_1RA0LG_0RG0RF_1RC---_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14861_14 : ~halts (TM_from_str "1RB0RE_0RC0RC_1LD0RD_1LA1RE_0LA0LF_1LC0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LC_1RD0LD_1RA1LE_0RA0RF_1RC0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
