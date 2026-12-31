(* SBC7_19256.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19256) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_19256_00 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RA1LD_0LC1LE_0LA0LF_1RC---_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LC_0LA1RD_0RC1RE_0RA0RF_1LC---_0RD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D C [1] [1] [1;0;1] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19256_01 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RD0LB_0RA0LE_0LF---_1RC1RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A D [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19256_02 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RD0LB_0RA0LE_1LF1LC_1RC1RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A D [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19256_03 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RD0LB_0RA0LE_1LF1RB_1RA1RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19256_04 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RD0LB_0RA0LE_1LF1RB_1RF1RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A D [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19256_05 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RE0LD_1LA1LF_1RB1RA_1RE0LD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19256_06 : ~halts (TM_from_str "1RB0RG_1LC1RC_1LD0LB_1RE1RA_0LC0RF_---0LC_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B A [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19256_07 : ~halts (TM_from_str "1RB0RG_1LC1RC_1LD0LB_1RE1RA_0LC0RF_---0RA_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B A [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_19256_08 : ~halts (TM_from_str "1RB0RG_1LC1RC_1LD0LB_1RE1RA_0LC1RF_---0RA_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B A [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19256_09 : ~halts (TM_from_str "1RB0RG_1LC1RC_1LD0LB_1RE1RA_1LE1RF_---0LC_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B A [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19256_10 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RD0LB_0LA0LE_1RB1LF_1RA0RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19256_11 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RD0LB_0LA0RE_0LE0LF_1RC0RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B A [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19256_12 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RD0LB_0LA0RE_0LE1LF_1RA0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19256_13 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RD0LB_0LA0RE_0LE1LF_1RC0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B A [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19256_14 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RD0LB_0LA0RE_0LE1LF_1RF0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B A [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.
