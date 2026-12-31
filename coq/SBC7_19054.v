(* SBC7_19054.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19054) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19054_00 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LD0LC_1LE0LA_1LF1RG_0RB---_0LG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_0RD0RC_1RE0RA_1RF1LG_0LB---_0RG1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19054_01 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LD0LC_1RE0RF_0RB0RD_0LB---_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19054_02 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LD0LC_1RE0RF_0RB0RD_0LB---_0RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19054_03 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LD0LC_1RE0RF_0RB1RD_0LB---_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19054_04 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LD0LC_1RE0RF_0RB1RF_0LB---_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19054_05 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LD0LC_1RE1LC_0RF---_1RC1RG_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19054_06 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LD0LC_1RE1LC_0RF---_1RG1RG_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19054_07 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LD0LD_0LE1LD_1RF1RG_1RB---_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19054_08 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LF0LD_0LE---_0RB1RC_1RE1LC_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19054_09 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LF1LD_0RA---_0RB1LC_1RE0LE_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19054_10 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LF1LD_0RE---_0RB0LC_1RE1LC_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19054_11 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LF1RD_---1LE_0RB0LC_1RE1LC_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19054_12 : ~halts (TM_from_str "1RB0RE_1LC1RG_0RA0LD_1RE0RF_1LD1RA_0LB1LE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=1 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19054_13 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD0LB_1LE1LA_1RF0RC_0RA1RF_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 1%nat D A F [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19054_14 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD0LC_0LE0LG_1RF---_1RB0RB_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD0RC_0RE0RG_1LF---_1LB0LB_0RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
