(* SBC7_17135.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17135) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17135_00 : ~halts (TM_from_str "1RB1RF_0LC0RD_---1RD_1LE0LB_1RG1LF_0LD0RE_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G E [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17135_01 : ~halts (TM_from_str "1RB1RF_0LC0RD_0LD1LC_0RE0RG_1LF0RA_1RE0LC_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17135_02 : ~halts (TM_from_str "1RB1RF_0LC0RD_0LD1LC_0RE1RG_1LF0RA_1RE0LC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17135_03 : ~halts (TM_from_str "1RB1RF_0LC0RD_0LG0RD_1RE---_1LF0RF_0RB0LC_1RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17135_04 : ~halts (TM_from_str "1RB1RF_0LC0RD_0LG0RD_1RE---_1LF0RF_0RB0LF_1RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17135_05 : ~halts (TM_from_str "1RB1RF_0LC0RD_0LG1LD_1LE0RE_1LA0RF_1LA0LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LD_0RG1RD_1RE0LE_1RA0LF_1RA0RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17135_06 : ~halts (TM_from_str "1RB1RF_0LC0RD_0LG1LD_1LE0RE_1LA0RF_1LA0LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LD_0RG1RD_1RE0LE_1RA0LF_1RA0RC_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17135_07 : ~halts (TM_from_str "1RB1RF_0LC0RD_0RB1LA_1RE0LA_1RA0RC_---1LG_0RD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17135_08 : ~halts (TM_from_str "1RB1RF_0LC0RD_0RB1LA_1RE0LA_1RA0RC_1RG1LD_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17135_09 : ~halts (TM_from_str "1RB1RF_0LC0RD_0RB1LA_1RE0RG_1RA0RC_1LF0LA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17135_10 : ~halts (TM_from_str "1RB1RF_0LC0RD_0RB1LA_1RE0RG_1RF0RC_1LF0LA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17135_11 : ~halts (TM_from_str "1RB1RF_0LC0RD_0RB1LA_1RE1RG_0RF0RC_1LF0LA_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17135_12 : ~halts (TM_from_str "1RB1RF_0LC0RD_0RB1LA_1RE1RG_0RF0RC_1LF0LA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17135_13 : ~halts (TM_from_str "1RB1RF_0LC0RD_0RB1LA_1RE1RG_1RA0RC_1LF0LA_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17135_14 : ~halts (TM_from_str "1RB1RF_0LC0RD_0RB1LA_1RE1RG_1RA0RC_1LF0LA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
