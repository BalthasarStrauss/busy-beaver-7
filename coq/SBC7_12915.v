(* SBC7_12915.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12915) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_12915_00 : ~halts (TM_from_str "1RB---_1LC1RD_1LD1LD_0LE0RD_0LF0RF_1RG0RB_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_1RD1RD_0RE0LD_0RF0LF_1LG0LB_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [0] [0] [1;0] [0] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12915_01 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_1RE0LE_0RF0LG_1RB0RF_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12915_02 : ~halts (TM_from_str "1RB---_1LC1RE_0LE0RD_1RG0LB_0RF0LG_0LD0RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12915_03 : ~halts (TM_from_str "1RB---_1LC1RE_1LE1RD_0LA0RC_1RF1LG_1LE0LB_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RE1LD_0RA0LC_1LF1RG_1RE0RB_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12915_04 : ~halts (TM_from_str "1RB---_1LC1RE_1LF0RD_1LF0RE_1RD1RC_1LG0LC_1LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12915_05 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LB_1RA0LE_0LF1RA_0LA1LG_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1LD0RB_1LA0RE_0RF1LA_0RA1RG_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B D F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_12915_06 : ~halts (TM_from_str "1RB---_1LC1RE_1RE0LD_0RE1RF_1LF0RA_0RG0RD_0LA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B F [0] [1] [1;0;1;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12915_07 : ~halts (TM_from_str "1RB---_1LC1RE_1RG0LD_0RE1RD_0LF0LD_0RG0RF_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12915_08 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE0LG_0RA1RG_0LE0RA_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_12915_09 : ~halts (TM_from_str "1RB---_1LC1RF_0LD1RD_0LF0LE_0RG1LC_1RE1RA_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12915_10 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB0LB_1RD0LG_0RC1RA_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12915_11 : ~halts (TM_from_str "1RB---_1LC1RF_0RA0LD_1LE---_1RB0LG_0LG1LE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_0LA0RD_1RE---_1LB0RG_0RG1RE_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12915_12 : ~halts (TM_from_str "1RB---_1LC1RF_1RB0LD_0LE1LD_1RA1RF_1RC0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12915_13 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_0RE1RG_0LB0RA_0LG1RD_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0110 d1a=- *)
Lemma sbc7_12915_14 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_1LB1LA_0RF0LE_0RG0LF_1RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [1] [0] [1;0] [0] [1;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
