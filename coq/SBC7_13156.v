(* SBC7_13156.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13156) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_13156_00 : ~halts (TM_from_str "1RB---_1LC1LB_0LA0LD_1LE0RF_1RD1LB_1RG0LA_0LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RB_0RA0RD_1RE0LF_1LD1RB_1LG0RA_0RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D C E [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_13156_01 : ~halts (TM_from_str "1RB---_1LC1LB_0LA0LD_1LE0RF_1RD1RB_1RG0LA_0LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RB_0RA0RD_1RE0LF_1LD1LB_1LG0RA_0RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D C E [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_13156_02 : ~halts (TM_from_str "1RB---_1LC1LB_1LD0LD_1RE0LE_0LF1RG_1LB0RD_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RB_1RD0RD_1LE0RE_0RF1LG_1RB0LD_1LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G B D [1] [1] [1;0;0] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13156_03 : ~halts (TM_from_str "1RB---_1LC1LC_1LF1LD_1RE1LG_0RC0LF_0LD0RD_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RC_1RF1RD_1LE1RG_0LC0RF_0RD0LD_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13156_04 : ~halts (TM_from_str "1RB---_1LC1LD_0LA0RD_1LF1RE_0RD0RG_0LB1RG_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RA0LD_1RF1LE_0LD0LG_0RB1LG_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13156_05 : ~halts (TM_from_str "1RB---_1LC1LD_0LD0RD_1RF1LE_0LF1LG_0RB0LC_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RD0LD_1LF1RE_0RF1RG_0LB0RC_0LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13156_06 : ~halts (TM_from_str "1RB---_1LC1LD_0LD1LD_1RE1LG_0RB0LF_0LD0RD_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RD1RD_1LE1RG_0LB0RF_0RD0LD_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13156_07 : ~halts (TM_from_str "1RB---_1LC1LD_0LE0RD_1RF1LC_1RF1LG_0RB0LC_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RE0LD_1LF1RC_1LF1RG_0LB0RC_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13156_08 : ~halts (TM_from_str "1RB---_1LC1LD_0LE0RD_1RF1LE_1RF1LG_0RB0LC_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RE0LD_1LF1RE_1LF1RG_0LB0RC_0RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13156_09 : ~halts (TM_from_str "1RB---_1LC1LD_0LE1LA_0RF0LE_1RD0LB_0RG0RD_1LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0RE1RA_0LF0RE_1LD0RB_0LG0LD_1RG1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13156_10 : ~halts (TM_from_str "1RB---_1LC1LD_0RA0RB_0LE0RD_1RF1LG_1RB0LD_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_0LA0LB_0RE0LD_1LF1RG_1LB0RD_0RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13156_11 : ~halts (TM_from_str "1RB---_1LC1LD_0RF0RB_1LE0RC_1RF1RG_0RA0RE_1RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13156_12 : ~halts (TM_from_str "1RB---_1LC1LD_0RG0LD_1LE1RC_1RF0LD_0LD0RA_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13156_13 : ~halts (TM_from_str "1RB---_1LC1LD_1LD0RB_0LE0RD_1RA1LF_0LG0LA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_1RD0LB_0RE0LD_1LA1RF_0RG0RA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13156_14 : ~halts (TM_from_str "1RB---_1LC1LD_1RD0LB_1LC0RE_1RF1RC_1RB0RG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
