(* SBC7_13448.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13448) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13448_00 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LA_1RE1RF_1RD1LE_1RA0RG_1LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13448_01 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LA_1RE1RG_0LE1LF_1RD1LF_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13448_02 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LA_1RE1RG_0LF1RE_1RD1LF_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13448_03 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LC_1RE1LA_1RA1RF_0RE0LG_0RF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13448_04 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LD_1LE0LC_1RF0RC_1LE1RG_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13448_05 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LD_1LE0LC_1RF1LE_1LE1RG_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13448_06 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LE_0RE---_0LG0RF_0LC1LD_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA---_1LD1RE_0LE---_0RG0LF_0RC1RD_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13448_07 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LE_1RA0RG_1LD1LF_1RG1RC_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13448_08 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LE_1RA1RG_1LF1LD_1RD0RC_0LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010 d1=011 d1a=1 *)
Lemma sbc7_13448_09 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LF_0RE1RA_1LC0RD_1RE1LG_1LC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E A [1] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13448_10 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LF_1LE1RG_1RD0RC_1LE0LC_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=0101 d1=1111 d1a=11 *)
Lemma sbc7_13448_11 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LG_1RD1RE_0RF0RD_1RA0LE_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E D [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=0101 d1=1111 d1a=11 *)
Lemma sbc7_13448_12 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LG_1RD1RE_0RF0RD_1RA1RA_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E D [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13448_13 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1RE_0RE1LF_0LF1RC_1RB0RG_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13448_14 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1RE_1RA0RC_0LF0LD_0LG1LF_1RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
