(* SBC7_13081.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13081) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13081_00 : ~halts (TM_from_str "1RB---_1LC0LD_1LG1RD_0LF1LE_1RC0LF_0LG0RE_0RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_1RG1LD_0RF1RE_1LC0RF_0RG0LE_0LE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13081_01 : ~halts (TM_from_str "1RB---_1LC0LD_1RD0RB_0RE0LD_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13081_02 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0LD_1LC1RE_0RF0RA_0RG0LB_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13081_03 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0LD_1LC1RE_0RF0RA_0RG0LD_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13081_04 : ~halts (TM_from_str "1RB---_1LC0LD_1RF0LD_0RE1RF_1LF0RA_0RG0RA_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_13081_05 : ~halts (TM_from_str "1RB---_1LC0LE_1LA1LD_1LE0RE_0RF0RG_1RB0LB_1RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B E [1] [1] [1;1;0] [1] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13081_06 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LB_0RF0RA_0RC0LE_0RG1LE_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13081_07 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LB_1LF0RA_0LC0RD_1RG0RF_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13081_08 : ~halts (TM_from_str "1RB---_1LC0LE_1RF1RD_0RG1LB_0RF1RD_0LB0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13081_09 : ~halts (TM_from_str "1RB---_1LC0LF_1LF0RD_1LA1RE_0RC0LB_0LG0LA_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RF0LD_1RA1LE_0LC0RB_0RG0RA_1LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13081_10 : ~halts (TM_from_str "1RB---_1LC0LF_1LF1LD_1RE1LG_0RC0LF_0LD0RD_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RF1RD_1LE1RG_0LC0RF_0RD0LD_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13081_11 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LD_0RE0LG_0LF0RA_1RG0RC_1RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13081_12 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0LD_1LC1RF_0LB0RA_0RG1RF_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_13081_13 : ~halts (TM_from_str "1RB---_1LC0LF_1RF0LD_1RE1LE_0RF0LB_1LD1RG_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E G [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13081_14 : ~halts (TM_from_str "1RB---_1LC0LG_0LD0RC_1RE1LF_0RB1LA_0LE0RB_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_0RD0LC_1LE1RF_0LB1RA_0RE0LB_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
