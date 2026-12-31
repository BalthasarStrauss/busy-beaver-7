(* SBC7_14027.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14027) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14027_00 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RF1LD_0RA1RB_0RF0LB_0LB0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14027_01 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RF1LD_0RA1RB_0RF0LE_0LB0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14027_02 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RF1LD_0RA1RB_0RF0LG_0LB0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14027_03 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RF1LD_0RA1RB_0RF1LD_0LB0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14027_04 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RF1LD_0RA1RF_0RF0RG_0LB0RA_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_14027_05 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RG1LD_1LA---_1LF0LF_0RC0LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1LG1RD_1RA---_1RF0RF_0LC0RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_14027_06 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RG1LD_1LA0LD_1LD0LF_0RC---_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1LG1RD_1RA0RD_1RD0RF_0LC---_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14027_07 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD1LD_0RA0LB_1LA---_1RG0LB_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14027_08 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD1RD_1RA0LA_0RB1RE_1RE0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14027_09 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD1RD_1RA0LA_0RB1RE_1RE0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14027_10 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD1RD_1RA0LA_0RB1RE_1RE0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14027_11 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD1RD_1RA0LA_0RB1RE_1RE1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14027_12 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD1RD_1RA0LA_0RB1RE_1RE1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14027_13 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD1RD_1RA0LA_0RB1RE_1RE1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14027_14 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LE0RD_1RC0RB_1LA0RB_0RG1LD_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.
