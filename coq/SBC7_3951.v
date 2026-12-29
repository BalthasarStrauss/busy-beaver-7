(* SBC7_3951.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3951) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3951_00 : ~halts (TM_from_str "1RB0LF_1LC---_1RB1RD_1LA0RE_1RD0RC_1LG0RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_1LB1LD_1RA0LE_1LD0LC_1RG0LA_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3951_01 : ~halts (TM_from_str "1RB0LF_1LC---_1RB1RD_1LA0RE_1RD0RC_1LG0RC_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_1LB1LD_1RA0LE_1LD0LC_1RG0LC_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3951_02 : ~halts (TM_from_str "1RB0LF_1LC---_1RD1LC_0LA1RE_1RF0RD_0RG0LA_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3951_03 : ~halts (TM_from_str "1RB0LF_1LC---_1RD1LC_0RB1RE_1RF0RD_1RG0LA_1LF0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3951_04 : ~halts (TM_from_str "1RB0LF_1LC---_1RD1RD_1LA0RE_1RD0RA_1LG1LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_1LD1LD_1RA0LE_1LD0LA_1RG1RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3951_05 : ~halts (TM_from_str "1RB0LF_1LC---_1RE0LD_0RE1RG_0LB0RF_1RG0RE_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3951_06 : ~halts (TM_from_str "1RB0LF_1LC---_1RE0LD_0RE1RG_0LB0RF_1RG1LC_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3951_07 : ~halts (TM_from_str "1RB0LF_1LC---_1RE0LD_0RE1RG_0LB1RF_1LG0RE_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3951_08 : ~halts (TM_from_str "1RB0LF_1LC---_1RE0LD_0RE1RG_0LB1RF_1LG1LC_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_3951_09 : ~halts (TM_from_str "1RB0LF_1LC---_1RE0LD_1LE0LA_1LF0RE_0RG1RC_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3951_10 : ~halts (TM_from_str "1RB0LF_1LC---_1RE0RD_0RB0LD_1LA0RC_1LG0RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_1LE0LD_0LB0RD_1RA0LC_1RG0LA_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3951_11 : ~halts (TM_from_str "1RB0LF_1LC---_1RE0RD_0RB0LD_1LA0RC_1LG0RD_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_1LE0LD_0LB0RD_1RA0LC_1RG0LD_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3951_12 : ~halts (TM_from_str "1RB0LF_1LC---_1RE0RD_0RB0LD_1LA0RC_1LG1LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_1LE0LD_0LB0RD_1RA0LC_1RG1RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3951_13 : ~halts (TM_from_str "1RB0LF_1LC---_1RE0RD_0RB1LC_1LA0RC_1LG0RD_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_1LE0LD_0LB1RC_1RA0LC_1RG0LD_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3951_14 : ~halts (TM_from_str "1RB0LF_1LC---_1RE0RD_0RB1LC_1LA0RC_1LG1LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_1LE0LD_0LB1RC_1RA0LC_1RG1RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
