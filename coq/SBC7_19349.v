(* SBC7_19349.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19349) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19349_00 : ~halts (TM_from_str "1RB1LA_1RC1RF_1LD0LG_1LA1LE_0LD0LC_1LB0RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19349_01 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD0LE_1LC1RG_1RA1LC_1RB0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19349_02 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD0LE_1LC1RG_1RF1LC_1RB0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_19349_03 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0RD_0LE0RB_0LF1RA_---1LE_1LG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G D [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19349_04 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LF_1RE1LA_0LF---_1RE1LC_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19349_05 : ~halts (TM_from_str "1RB1LB_0LB0LC_0LD0LG_1RE1LF_0RF0RA_1LC0RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RB0RC_0RD0RG_1LE1RF_0LF0LA_1RC0LC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19349_06 : ~halts (TM_from_str "1RB1LB_0LB1LC_1LD0RA_1RE0RB_0RG1RF_0RD0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19349_07 : ~halts (TM_from_str "1RB1LB_0LB1LC_1LD0RA_1RE0RB_1RG1RF_0RD0RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19349_08 : ~halts (TM_from_str "1RB1LB_0LC---_0LC1LD_1LE0RA_1RF0RC_1RB1RG_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19349_09 : ~halts (TM_from_str "1RB1LB_0LC---_0LG0LD_0RE0RE_0RF0RD_1LB1RG_1RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19349_10 : ~halts (TM_from_str "1RB1LB_0LC---_0RD1LC_1LF1RE_0RC1RF_0LG0RA_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_0LD1RC_1RF1LE_0LC1LF_0RG0LA_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G C [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19349_11 : ~halts (TM_from_str "1RB1LB_0LC---_0RE0LD_0LE0LC_1RF1LG_0RG0RA_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_0LE0RD_0RE0RC_1LF1RG_0LG0LA_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_19349_12 : ~halts (TM_from_str "1RB1LB_0LC---_1LD0RD_1RE0LG_0LA0RF_1RC1RB_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RD0LD_1LE0RG_0RA0LF_1LC1LB_1RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19349_13 : ~halts (TM_from_str "1RB1LB_0LC---_1RE1LD_0RA0RG_0RF0LD_1LB1RC_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19349_14 : ~halts (TM_from_str "1RB1LB_0LC0LC_0RD0RB_1RE0LB_1LF0RA_1LD0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RC_0LD0LB_1LE0RB_1RF0LA_1RD0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
