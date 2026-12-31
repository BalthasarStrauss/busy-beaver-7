(* SBC7_13078.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13078) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13078_00 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LF_1LA0RA_1RG1LG_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RF_1RA0LA_1LG1RG_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13078_01 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_1LE0LF_1RB0RB_1LD1LG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_1RE0RF_1LB0LB_1RD1RG_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13078_02 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RF_0LE0LG_1LB1LC_0LA0RG_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LF_0RE0RG_1RB1RC_0RA0LG_0RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13078_03 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1LG_0LE0RA_0RA1RF_1LC0LC_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1RG_0RE0LA_0LA1LF_1RC0RC_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_13078_04 : ~halts (TM_from_str "1RB---_0RC1RC_0LD0RC_1LE0RG_0RF1LC_0RA0LG_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LC_0RD0LC_1RE0LG_0LF1RC_0LA0RG_1LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13078_05 : ~halts (TM_from_str "1RB---_0RC1RC_0LD0RE_1RE0LE_1RF1LG_1LC0LG_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13078_06 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0LD_0RE1LB_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13078_07 : ~halts (TM_from_str "1RB---_0RC1RC_1RD1RF_1LE0RC_1LG0LF_1LE0RD_1LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13078_08 : ~halts (TM_from_str "1RB---_0RC1RE_0LD0RG_1RE0LG_0RF1RA_1LC1RB_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_13078_09 : ~halts (TM_from_str "1RB---_0RC1RE_0RD1RB_1LE0RA_1LF0LE_0LG1LB_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_13078_10 : ~halts (TM_from_str "1RB---_0RC1RE_1RD0LE_0LB0RA_0LF0RE_1LG0LF_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1LD0RE_0RB0LA_0RF0LE_1RG0RF_1LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13078_11 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0RD_0LE0RA_1LA1LF_0LG---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1RD0LD_0RE0LA_1RA1RF_0RG---_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_13078_12 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0LD_1LE1RB_0LG0LF_0RD0LC_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B G [0] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_13078_13 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0LD_1LE1RB_0LG0LF_0RD1LC_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B G [0] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_13078_14 : ~halts (TM_from_str "1RB---_0RC1RG_1LB0LD_1LE1RB_0LG0LF_1RE0LC_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B G [0] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.
