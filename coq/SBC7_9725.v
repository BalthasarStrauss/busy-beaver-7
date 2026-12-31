(* SBC7_9725.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9725) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9725_00 : ~halts (TM_from_str "1RB1LF_0RC---_0LD0RG_1RE0LG_1LE0LA_0LD0LB_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_0RD0LG_1LE0RG_1RE0RA_0RD0RB_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9725_01 : ~halts (TM_from_str "1RB1LF_0RC---_0LD0RG_1RE0LG_1LE0LA_0LD1LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_0RD0LG_1LE0RG_1RE0RA_0RD1RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9725_02 : ~halts (TM_from_str "1RB1LF_0RC---_0LD0RG_1RE0LG_1LE0RF_0LD1LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_0RD0LG_1LE0RG_1RE0LF_0RD1RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9725_03 : ~halts (TM_from_str "1RB1LF_0RC---_0LD1LD_0RE0LC_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9725_04 : ~halts (TM_from_str "1RB1LF_0RC---_0LD1LD_0RE0LE_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9725_05 : ~halts (TM_from_str "1RB1LF_0RC---_0LD1RD_1RE0LF_1LF0LF_0LG0RA_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_0RD1LD_1LE0RF_1RF0RF_0RG0LA_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9725_06 : ~halts (TM_from_str "1RB1LF_0RC---_0LD1RD_1RE0LF_1LF1LC_0LG0RA_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_0RD1LD_1LE0RF_1RF1RC_0RG0LA_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_9725_07 : ~halts (TM_from_str "1RB1LF_0RC---_0LD1RE_1LE1LF_0RF0RC_1LG1LB_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_0RD1LE_1RE1RF_0LF0LC_1RG1RB_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_9725_08 : ~halts (TM_from_str "1RB1LF_0RC---_0LD1RE_1LE1RG_0RF0RC_1LG1LB_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_0RD1LE_1RE1LG_0LF0LC_1RG1RB_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9725_09 : ~halts (TM_from_str "1RB1LF_0RC---_0LD1RG_0RE0LC_1LF1LB_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9725_10 : ~halts (TM_from_str "1RB1LF_0RC---_0LD1RG_0RE0LC_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9725_11 : ~halts (TM_from_str "1RB1LF_0RC---_0LD1RG_0RE0LE_1LF1LB_0LA0RD_0RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9725_12 : ~halts (TM_from_str "1RB1LF_0RC---_0LD1RG_0RE0LE_1LF1LB_0LA0RD_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9725_13 : ~halts (TM_from_str "1RB1LF_0RC---_0LD1RG_0RE0LE_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_9725_14 : ~halts (TM_from_str "1RB1LF_0RC---_0LD1RG_1LE1RB_0LA0RF_0LA1LC_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
