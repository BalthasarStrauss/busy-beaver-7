(* SBC7_10128.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10128) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10128_00 : ~halts (TM_from_str "1RB1LG_0LC---_0RD1RD_0RE0LF_1LF1RD_0LA0RA_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LD1LD_0LE0RF_1RF1LD_0RA0LA_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10128_01 : ~halts (TM_from_str "1RB1LG_0LC---_0RD1RD_0RE0LF_1LF1RD_0LA0RA_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LD1LD_0LE0RF_1RF1LD_0RA0LA_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_10128_02 : ~halts (TM_from_str "1RB1LG_0LC---_0RE0LD_1RC1LG_0RF0RC_1RA1RD_0LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_10128_03 : ~halts (TM_from_str "1RB1LG_0LC---_0RE0LD_1RC1RG_0RF0RC_1RA1RD_0LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10128_04 : ~halts (TM_from_str "1RB1LG_0LC---_0RE1RD_1LE0RE_0LA1RF_0RD0LE_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LE1LD_1RE0LE_0RA1LF_0LD0RE_0RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10128_05 : ~halts (TM_from_str "1RB1LG_0LC---_0RF1RD_0RE0LF_1LF0RF_0LA0RB_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LF1LD_0LE0RF_1RF0LF_0RA0LB_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10128_06 : ~halts (TM_from_str "1RB1LG_0LC---_0RF1RD_0RE0LF_1LF0RF_0LA0RB_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LF1LD_0LE0RF_1RF0LF_0RA0LB_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10128_07 : ~halts (TM_from_str "1RB1LG_0LC---_0RF1RD_0RE0LF_1LF0RF_0LA0RF_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LF1LD_0LE0RF_1RF0LF_0RA0LF_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10128_08 : ~halts (TM_from_str "1RB1LG_0LC---_0RF1RD_0RE0LF_1LF0RF_0LA1LD_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LF1LD_0LE0RF_1RF0LF_0RA1RD_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10128_09 : ~halts (TM_from_str "1RB1LG_0LC---_0RF1RD_0RE0LF_1LF0RF_0LA1RB_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LF1LD_0LE0RF_1RF0LF_0RA1LB_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10128_10 : ~halts (TM_from_str "1RB1LG_0LC---_0RF1RD_0RE0LF_1LF0RF_0LA1RD_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LF1LD_0LE0RF_1RF0LF_0RA1LD_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10128_11 : ~halts (TM_from_str "1RB1LG_0LC---_0RF1RD_0RE0LF_1LF1RD_0LA0RA_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LF1LD_0LE0RF_1RF1LD_0RA0LA_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10128_12 : ~halts (TM_from_str "1RB1LG_0LC---_0RF1RD_0RE0LF_1LF1RD_0LA0RA_0LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LF1LD_0LE0RF_1RF1LD_0RA0LA_0RD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10128_13 : ~halts (TM_from_str "1RB1LG_0LC---_0RF1RD_0RE0LF_1LF1RD_0LA0RC_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_0LF1LD_0LE0RF_1RF1LD_0RA0LC_0RD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10128_14 : ~halts (TM_from_str "1RB1LG_0LC---_0RF1RD_0RE0RB_0LF1RC_1LG0RD_0LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat G F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
