(* SBC7_14634.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14634) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14634_00 : ~halts (TM_from_str "1RB0RC_0RC1RG_0LD1LF_1LE---_1RD0LA_1LA1RG_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14634_01 : ~halts (TM_from_str "1RB0RC_0RC1RG_1RD0LE_1RE1RF_1LC1LB_1RB---_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14634_02 : ~halts (TM_from_str "1RB0RC_0RC1RG_1RD0LE_1RE1RF_1LC1LB_1RB---_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14634_03 : ~halts (TM_from_str "1RB0RC_1LA---_0LE0LD_1LC1LA_1LF0RG_0RE1LD_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA---_0RE0RD_1RC1RA_1RF0LG_0LE1RD_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14634_04 : ~halts (TM_from_str "1RB0RC_1LA---_0RD0LD_1LE1RG_0LF0RC_1RC1LE_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14634_05 : ~halts (TM_from_str "1RB0RC_1LA---_0RD0LD_1LE1RG_0LF0RC_1RC1RB_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14634_06 : ~halts (TM_from_str "1RB0RC_1LA---_0RD0LD_1LE1RG_0LF0RC_1RC1RD_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14634_07 : ~halts (TM_from_str "1RB0RC_1LA---_0RE0LD_1RE1LD_0LF0RG_1RG1LD_1RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14634_08 : ~halts (TM_from_str "1RB0RC_1LA---_0RE1RD_1RE0LF_1LD0RG_1LD1LE_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14634_09 : ~halts (TM_from_str "1RB0RC_1LA---_0RF1LD_0LE0RA_1RC0LG_1RD1RE_1RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14634_10 : ~halts (TM_from_str "1RB0RC_1LA---_0RF1RD_0LE0RA_1RG0LC_1LD1RE_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14634_11 : ~halts (TM_from_str "1RB0RC_1LA---_0RF1RD_1LE0RF_1RG1LC_0RG0LD_0LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14634_12 : ~halts (TM_from_str "1RB0RC_1LA---_0RF1RD_1LE0RF_1RG1LC_0RG0LD_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14634_13 : ~halts (TM_from_str "1RB0RC_1LA---_1LA1LD_0LE0RD_1RF1LG_1RC0LD_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA---_1RA1RD_0RE0LD_1LF1RG_1LC0RD_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_14634_14 : ~halts (TM_from_str "1RB0RC_1LA---_1LD0RD_1LE0RG_1RA1LF_0LG0RD_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA---_1RD0LD_1RE0LG_1LA1RF_0RG0LD_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.
