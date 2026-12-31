(* SBC7_12969.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12969) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12969_00 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LC1RG_0LB0RA_0RE0LA_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12969_01 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LC1RG_0LB0RA_0RE0LB_1LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12969_02 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LC1RG_0LB0RA_0RE1LG_1RG0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12969_03 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LC1RG_0LD0RA_0RE0LB_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12969_04 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LC1RG_0LD0RA_0RE0LB_1RG1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12969_05 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LC1RG_0LD0RA_0RE0LD_1LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12969_06 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LC1RG_0LD0RA_0RE0LD_1RG1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12969_07 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LC1RG_0LD0RA_0RE0LF_1LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12969_08 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LC1RG_1LG0RA_0RE0LB_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12969_09 : ~halts (TM_from_str "1RB---_1LC0RF_1RE1LD_1RE1LB_0LG0LF_0LC1LE_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LE1RD_1LE1RB_0RG0RF_0RC1RE_1LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12969_10 : ~halts (TM_from_str "1RB---_1LC0RF_1RG0LD_0RE1RD_0LF1RE_0RG0LB_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12969_11 : ~halts (TM_from_str "1RB---_1LC0RF_1RG0RD_1LE1LD_0RF1RB_0RG0LB_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12969_12 : ~halts (TM_from_str "1RB---_1LC0RF_1RG1LD_1LE1RB_0RB1RC_0RG0LB_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_12969_13 : ~halts (TM_from_str "1RB---_1LC0RG_0LD0LB_1LE0RB_0RF1RE_1RB0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12969_14 : ~halts (TM_from_str "1RB---_1LC0RG_0RC0LD_1LE1RC_1RF0LD_1LC0RA_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
