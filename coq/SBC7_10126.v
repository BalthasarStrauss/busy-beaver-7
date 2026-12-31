(* SBC7_10126.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10126) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10126_00 : ~halts (TM_from_str "1RB1LG_0LC---_0RC1RD_0RE0LF_1LF0RF_0LA1LB_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LC1LD_0LE0RF_1RF0LF_0RA1RB_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10126_01 : ~halts (TM_from_str "1RB1LG_0LC---_0RC1RD_0RE0LF_1LF0RF_0LA1LB_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LC1LD_0LE0RF_1RF0LF_0RA1RB_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10126_02 : ~halts (TM_from_str "1RB1LG_0LC---_0RC1RD_0RE0LF_1LF0RF_0LA1RB_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LC1LD_0LE0RF_1RF0LF_0RA1LB_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10126_03 : ~halts (TM_from_str "1RB1LG_0LC---_0RC1RD_0RE0LF_1LF0RF_0LA1RD_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LC1LD_0LE0RF_1RF0LF_0RA1LD_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10126_04 : ~halts (TM_from_str "1RB1LG_0LC---_0RC1RD_0RE0LF_1LF1LC_0LA0RA_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LC1LD_0LE0RF_1RF1RC_0RA0LA_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10126_05 : ~halts (TM_from_str "1RB1LG_0LC---_0RC1RD_0RE0LF_1LF1LC_0LA0RA_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LC1LD_0LE0RF_1RF1RC_0RA0LA_0RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10126_06 : ~halts (TM_from_str "1RB1LG_0LC---_0RC1RD_0RE0LF_1LF1LC_0LA0RA_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LC1LD_0LE0RF_1RF1RC_0RA0LA_0RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10126_07 : ~halts (TM_from_str "1RB1LG_0LC---_0RC1RD_0RE0LF_1LF1RD_0LA0RA_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LC1LD_0LE0RF_1RF1LD_0RA0LA_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10126_08 : ~halts (TM_from_str "1RB1LG_0LC---_0RC1RD_0RE0LF_1LF1RD_0LA0RA_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LC1LD_0LE0RF_1RF1LD_0RA0LA_0RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10126_09 : ~halts (TM_from_str "1RB1LG_0LC---_0RD1LD_0LE0RF_1RF1LD_0RG0LA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10126_10 : ~halts (TM_from_str "1RB1LG_0LC---_0RD1LD_0LE0RF_1RF1RB_0RG0LA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10126_11 : ~halts (TM_from_str "1RB1LG_0LC---_0RD1LD_1RE0LA_1RF0RE_1RA1RG_1LE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_10126_12 : ~halts (TM_from_str "1RB1LG_0LC---_0RD1RC_0RE0RC_1RF1RA_0LA0LA_0LF0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10126_13 : ~halts (TM_from_str "1RB1LG_0LC---_0RD1RC_0RE0RC_1RF1RA_0LA0LA_0LF0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10126_14 : ~halts (TM_from_str "1RB1LG_0LC---_0RD1RC_0RE0RC_1RF1RA_0LA0LA_0LF1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.
