(* SBC7_2242.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2242) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2242_00 : ~halts (TM_from_str "1RB0LC_1LC---_1LG0RD_0RG1LE_1RF0RA_1LA0RE_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC---_1RG0LD_0LG1RE_1LF0LA_1RA0LE_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2242_01 : ~halts (TM_from_str "1RB0LC_1LC---_1LG1RD_0LE0RE_1RF0RA_1LA1LC_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC---_1RG1LD_0RE0LE_1LF0LA_1RA1RC_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_2242_02 : ~halts (TM_from_str "1RB0LC_1LC---_1RE0LD_1LE0LG_1LC0RF_0RA1RC_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC---_1LE0RD_1RE0RG_1RC0LF_0LA1LC_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_2242_03 : ~halts (TM_from_str "1RB0LC_1LC---_1RE0LD_1LE0LG_1LC0RF_0RA1RC_0LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC---_1LE0RD_1RE0RG_1RC0LF_0LA1LC_0RF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_2242_04 : ~halts (TM_from_str "1RB0LC_1LC---_1RE0LD_1LE0LG_1LC0RF_0RA1RC_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC---_1LE0RD_1RE0RG_1RC0LF_0LA1LC_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_2242_05 : ~halts (TM_from_str "1RB0LC_1LC---_1RE0LD_1LE0LG_1LC0RF_0RA1RC_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC---_1LE0RD_1RE0RG_1RC0LF_0LA1LC_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_2242_06 : ~halts (TM_from_str "1RB0LC_1LC---_1RE0LD_1LE0LG_1LC0RF_0RA1RC_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC---_1LE0RD_1RE0RG_1RC0LF_0LA1LC_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_2242_07 : ~halts (TM_from_str "1RB0LC_1LC---_1RE0LD_1LE0LG_1LC0RF_0RA1RC_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC---_1LE0RD_1RE0RG_1RC0LF_0LA1LC_1LE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_2242_08 : ~halts (TM_from_str "1RB0LC_1LC---_1RE0LD_1LE0LG_1LC0RF_0RA1RC_1RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC---_1LE0RD_1RE0RG_1RC0LF_0LA1LC_1LE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_2242_09 : ~halts (TM_from_str "1RB0LC_1LC---_1RE0LD_1LE0LG_1LC0RF_0RA1RC_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC---_1LE0RD_1RE0RG_1RC0LF_0LA1LC_1LE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_2242_10 : ~halts (TM_from_str "1RB0LC_1LC---_1RE0LD_1LE0LG_1LC0RF_0RA1RG_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC---_1LE0RD_1RE0RG_1RC0LF_0LA1LG_1LE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_2242_11 : ~halts (TM_from_str "1RB0LC_1LC---_1RE0LD_1LE0LG_1LC0RF_0RA1RG_1RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC---_1LE0RD_1RE0RG_1RC0LF_0LA1LG_1LE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2242_12 : ~halts (TM_from_str "1RB0LC_1LC---_1RE0LD_1LE1RA_1RF0LG_1LC0RF_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC---_1LE0RD_1RE1LA_1LF0RG_1RC0LF_1RD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2242_13 : ~halts (TM_from_str "1RB0LC_1LC---_1RE1LD_0LC1RA_0RF0LG_1RD1RC_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2242_14 : ~halts (TM_from_str "1RB0LC_1LC---_1RE1LD_0LC1RA_0RF1LG_1RD1RC_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
