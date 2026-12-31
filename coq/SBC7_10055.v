(* SBC7_10055.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10055) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10055_00 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1LF_1LE1RC_0LA1RC_0LG0LB_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD1RF_1RE1LC_0RA1LC_0RG0RB_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10055_01 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1LF_1LE1RC_0LA1RC_0LG0LB_0LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD1RF_1RE1LC_0RA1LC_0RG0RB_0RE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10055_02 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1LF_1LE1RC_0LA1RC_0LG0LB_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD1RF_1RE1LC_0RA1LC_0RG0RB_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10055_03 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1LF_1LE1RC_0LA1RC_0LG0LB_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD1RF_1RE1LC_0RA1LC_0RG0RB_0LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10055_04 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1LF_1LE1RC_0LA1RC_0LG0LB_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD1RF_1RE1LC_0RA1LC_0RG0RB_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10055_05 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1LF_1LE1RC_0LA1RC_0LG0LB_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD1RF_1RE1LC_0RA1LC_0RG0RB_1LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10055_06 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1LF_1LE1RC_0LA1RC_0LG0LB_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD1RF_1RE1LC_0RA1LC_0RG0RB_1LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10055_07 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1LF_1LE1RC_0LA1RC_0LG0LB_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD1RF_1RE1LC_0RA1LC_0RG0RB_1LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_10055_08 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1LF_1RE0LC_1LA1RC_0LC1LG_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_0LD1RF_1LE0RC_1RA1LC_0RC1RG_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_10055_09 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1LG_1RE1RA_0LA0LA_0LE0LC_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_10055_10 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1LG_1RE1RA_0LA0LA_0LE0LC_1RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_10055_11 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1LG_1RE1RA_0LA0LA_0LE1RE_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_10055_12 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1LG_1RE1RA_0LA0LA_0LE1RE_1RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_10055_13 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1LG_1RE1RA_0LA0LA_0LE1RF_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_10055_14 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1LG_1RE1RA_0LA0LA_0LE1RF_1RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.
