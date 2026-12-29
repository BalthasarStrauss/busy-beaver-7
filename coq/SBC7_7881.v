(* SBC7_7881.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7881) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7881_00 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0RG_1LE1LB_0LF---_0LA0LE_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0LG_1RE1RB_0RF---_0RA0RE_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7881_01 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0RG_1LE1LB_0LF---_0LA0LE_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0LG_1RE1RB_0RF---_0RA0RE_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_7881_02 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0RG_1LE1LB_0LF1LF_0LA0LE_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0LG_1RE1RB_0RF1RF_0RA0RE_0LE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7881_03 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0RG_1LE1RG_0LF---_0LA0LE_0RC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0LG_1RE1LG_0RF---_0RA0RE_0LC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011000 d1=011001 d1a=- *)
Lemma sbc7_7881_04 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0RG_1LE1RG_0LF1LB_0LA0LE_0RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0LG_1RE1LG_0RF1RB_0RA0RE_0LE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;0] [0;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7881_05 : ~halts (TM_from_str "1RB1LD_0RC---_0RD0RG_1LE1RG_0LF1RB_0LA0LE_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD0LG_1RE1LG_0RF1LB_0RA0RE_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7881_06 : ~halts (TM_from_str "1RB1LD_0RC---_0RD1LC_1LE0RG_0LF---_0LA0LE_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD1RC_1RE0LG_0RF---_0RA0RE_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7881_07 : ~halts (TM_from_str "1RB1LD_0RC---_0RD1LC_1LE0RG_0LF---_0LA0LE_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD1RC_1RE0LG_0RF---_0RA0RE_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7881_08 : ~halts (TM_from_str "1RB1LD_0RC---_0RD1LC_1LE0RG_0LF---_0LA0LE_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD1RC_1RE0LG_0RF---_0RA0RE_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7881_09 : ~halts (TM_from_str "1RB1LD_0RC---_0RD1LC_1LE0RG_0LF---_0LA0LE_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD1RC_1RE0LG_0RF---_0RA0RE_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7881_10 : ~halts (TM_from_str "1RB1LD_0RC---_0RD1LC_1LE0RG_0LF---_0LA0LE_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD1RC_1RE0LG_0RF---_0RA0RE_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7881_11 : ~halts (TM_from_str "1RB1LD_0RC---_0RD1LC_1LE0RG_0LF0LG_0LA0LE_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD1RC_1RE0LG_0RF0RG_0RA0RE_0LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7881_12 : ~halts (TM_from_str "1RB1LD_0RC---_0RD1LC_1LE0RG_0LF1LF_0LA0LE_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD1RC_1RE0LG_0RF1RF_0RA0RE_0LE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7881_13 : ~halts (TM_from_str "1RB1LD_0RC---_0RD1LC_1LE1RG_0LF0LB_0LA0LE_0RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD1RC_1RE1LG_0RF0RB_0RA0RE_0LC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_7881_14 : ~halts (TM_from_str "1RB1LD_0RC---_0RD1LE_1LB0RF_0LF0LA_1RG1LC_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD1RE_1RB0LF_0RF0RA_1LG1RC_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1;0;0;1] [1;0;1] 15000%N. Qed.
