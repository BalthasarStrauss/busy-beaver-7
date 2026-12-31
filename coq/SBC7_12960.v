(* SBC7_12960.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12960) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12960_00 : ~halts (TM_from_str "1RB---_1LC0LC_1LE1LD_0LE0LB_1LF0RG_0RE0LA_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_1RE1RD_0RE0RB_1RF0LG_0LE0RA_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12960_01 : ~halts (TM_from_str "1RB---_1LC0LC_1LF1LD_0LE0LB_1LF0RG_1RE0LA_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_1RF1RD_0RE0RB_1RF0LG_1LE0RA_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12960_02 : ~halts (TM_from_str "1RB---_1LC0LC_1LG1RD_0RE1LE_0RF0LE_0LC0RA_1RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12960_03 : ~halts (TM_from_str "1RB---_1LC0LC_1RE1RD_0RG1LB_0LF0RA_1RE1LC_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12960_04 : ~halts (TM_from_str "1RB---_1LC0LD_0RE1RD_0LF1RC_1LD1RC_0RA1LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0LE1LD_0RF1LC_1RD1LC_0LA1RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12960_05 : ~halts (TM_from_str "1RB---_1LC0LD_0RF0RB_1LA1LE_1RC0LC_0LB0RG_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0LF0LB_1RA1RE_1LC0RC_0RB0LG_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12960_06 : ~halts (TM_from_str "1RB---_1LC0LD_0RF1LD_1LE1RC_1RF0LB_1RG0LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0LF1RD_1RE1LC_1LF0RB_1LG0RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12960_07 : ~halts (TM_from_str "1RB---_1LC0LD_0RG0LD_1LE1RF_1RF0LD_0RC0RA_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=011 d1a=01 *)
Lemma sbc7_12960_08 : ~halts (TM_from_str "1RB---_1LC0LD_1LE0RB_1LA1LB_1LF0RG_1RE1LA_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_1RE0LB_1RA1RB_1RF0LG_1LE1RA_1LE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G B A [0] [1] [0] [1] [0;0;1] [0;1;1] [0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12960_09 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0LD_1LC1RE_0RF0RA_0RG0LB_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12960_10 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0LD_1LC1RF_0LB0RA_1LD0RG_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12960_11 : ~halts (TM_from_str "1RB---_1LC0LD_1RE0LD_1RE1RF_1LF0RA_0RG0RG_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12960_12 : ~halts (TM_from_str "1RB---_1LC0LD_1RF0LD_0RE1RF_0LB0RA_0RG0RA_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12960_13 : ~halts (TM_from_str "1RB---_1LC0LD_1RF1LD_0RE1RG_0RF0LB_1LG0RA_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12960_14 : ~halts (TM_from_str "1RB---_1LC0LD_1RG0LD_0LE1RE_0RF1RF_0RG1RG_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
