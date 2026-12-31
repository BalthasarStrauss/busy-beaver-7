(* SBC7_19130.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19130) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_19130_00 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RC0LD_1LE1LC_1RA1RE_0LE---_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_19130_01 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RC0LD_1LE1LC_1RA1RE_0LE---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_19130_02 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RC0LD_1LE1LC_1RA1RE_0LE---_1RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_19130_03 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RC0LD_1LE1LC_1RA1RE_0LG---_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_19130_04 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RC0LD_1LE1LC_1RA1RE_0LG---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_19130_05 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RC0LD_1LE1LC_1RA1RE_0LG---_1RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19130_06 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RD0LB_0LA0RE_1RA1RA_0RD---_0LG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19130_07 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RD0RD_0RB0LE_0LF1LA_0RG1LB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19130_08 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RD1LB_1LB0RE_0LA1RA_1LB0RD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_19130_09 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RF0LD_0LE---_1LC0LG_0LG1RC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_19130_10 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LD1LB_1RE0LE_0LB---_0RD1RG_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_0RD1RB_1LE0RE_0RB---_0LD1LG_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [1;1;0;1;1;1] [1;0;0;1;0;0] [1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19130_11 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LE1LD_0LE0LA_1RA0LB_---0RG_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_0RE1RD_0RE0RA_1LA0RB_---0LG_1LA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19130_12 : ~halts (TM_from_str "1RB0RF_1LC1LA_0RA1RD_1LE1LD_1RA0LD_1RG1RE_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_19130_13 : ~halts (TM_from_str "1RB0RF_1LC1LA_0RG1LD_1RC1LE_0LF0LC_0LD0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_0LG1RD_1LC1RE_0RF0RC_0RD0RF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_19130_14 : ~halts (TM_from_str "1RB0RF_1LC1LA_0RG1LD_1RC1LE_0LF0RA_0LD0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_0LG1RD_1LC1RE_0RF0LA_0RD0RF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.
