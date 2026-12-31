(* SBC7_17934.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17934) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17934_00 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0LD_0RB1LE_0LF0LC_1LA0RG_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE0RD_0LB1RE_0RF0RC_1RA0LG_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17934_01 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0LD_0RB1LE_0LF0LC_1LA1LD_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE0RD_0LB1RE_0RF0RC_1RA1RD_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17934_02 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0LD_0RB1LE_0LF0LC_1LA1LD_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE0RD_0LB1RE_0RF0RC_1RA1RD_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17934_03 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0LD_0RB1LE_0LF0LC_1LG1LD_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE0RD_0LB1RE_0RF0RC_1RG1RD_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17934_04 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1LD_1LE0RE_0LF0LC_1LA0RA_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE1RD_1RE0LE_0RF0RC_1RA0LA_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17934_05 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1LD_1LE0RE_0LF0LC_1LA0RA_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE1RD_1RE0LE_0RF0RC_1RA0LA_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17934_06 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1LD_1LE0RE_0LF0LC_1LA0RG_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE1RD_1RE0LE_0RF0RC_1RA0LG_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17934_07 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1LD_1LE0RE_0LF0LC_1LA0RG_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE1RD_1RE0LE_0RF0RC_1RA0LG_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17934_08 : ~halts (TM_from_str "1RB---_1LC0RG_1LF0RD_1RB1LE_0LC0RA_1RB0LG_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RF0LD_1LB1RE_0RC0LA_1LB0RG_1RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_17934_09 : ~halts (TM_from_str "1RB---_1LC1LF_1RF1LD_1LE0RG_0LC0LF_0RD0LA_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RF_1LF1RD_1RE0LG_0RC0RF_0LD0RA_1LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F D [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17934_10 : ~halts (TM_from_str "1RB---_1LC1LG_1LA0LD_1RE0LD_0RF1RF_0LB1RA_0RG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17934_11 : ~halts (TM_from_str "1RB---_1LC1LG_1RE1LD_1RE0LF_1LB0RF_0LG0RC_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1LE1RD_1LE0RF_1RB0LF_0RG0LC_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [0;1] [0] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_17934_12 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LD_0LE0LC_1LF0RF_1RE1RG_1RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RD_0RE0RC_1RF0LF_1LE1LG_1LA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D C [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17934_13 : ~halts (TM_from_str "1RB---_1LC1RG_0RA0LD_1LE1RG_1LF0LF_0LC1RB_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0LA0RD_1RE1LG_1RF0RF_0RC1LB_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17934_14 : ~halts (TM_from_str "1RB---_1LC1RG_1RF0LD_1LE0RA_1LC0LF_0LC0RD_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1LF0RD_1RE0LA_1RC0RF_0RC0LD_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
