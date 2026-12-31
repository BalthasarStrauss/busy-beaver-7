(* SBC7_14768.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14768) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14768_00 : ~halts (TM_from_str "1RB0RD_1LC0RG_1LA1RD_0LG0LE_1LG0LF_1LA---_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_1RA1LD_0RG0RE_1RG0RF_1RA---_1RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14768_01 : ~halts (TM_from_str "1RB0RD_1LC0RG_1LC1LD_1RC1LE_1LF---_1RB0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_1RC1RD_1LC1RE_1RF---_1LB0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14768_02 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RA0LD_1LE1RF_0LF0RC_0RB1RD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14768_03 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RA0RA_1LE1RF_0LF---_0RB0LG_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14768_04 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RA1LC_0RF1LE_0LC0RD_---1LA_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14768_05 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RA1RA_1LE1RF_0LF---_0RB0LG_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14768_06 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RA1RD_1LF1RE_0RB0LG_0LE---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14768_07 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RB1RD_0RB1LE_0RF0LE_0LB---_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14768_08 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RD0LB_0LB0RE_0LF---_0RA1RF_1LE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14768_09 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RE0LD_1LB1RB_1RD1RF_---1RA_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=111 d1=100 d1a=- *)
Lemma sbc7_14768_10 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RE1LD_1LB0LF_0RA1RA_1RC0RE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1;1] [1] [1;1;1] [1;0;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14768_11 : ~halts (TM_from_str "1RB0RD_1LC1LA_---1RA_1LE0RE_0LF1LG_1RA0LE_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RA_---1LA_1RE0LE_0RF1RG_1LA0RE_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14768_12 : ~halts (TM_from_str "1RB0RD_1LC1LA_0LE0RD_0RB0RC_1RD1LF_0LG---_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RA_0RE0LD_0LB0LC_1LD1RF_0RG---_1RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14768_13 : ~halts (TM_from_str "1RB0RD_1LC1LA_0LE1LA_---0RC_1RF1LG_0RB0LC_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RA_0RE1RA_---0LC_1LF1RG_0LB0RC_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14768_14 : ~halts (TM_from_str "1RB0RD_1LC1LA_0LF0LD_0LE1LC_1RA0LB_0LG0RE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RA_0RF0RD_0RE1RC_1LA0RB_0RG0LE_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
