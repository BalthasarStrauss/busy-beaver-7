(* SBC7_19034.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19034) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19034_00 : ~halts (TM_from_str "1RB0RE_1LC0RE_1RA0LD_0LB0LG_0LF1RC_1LB---_1LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1LA0RD_0RB0RG_0RF1LC_1RB---_1RE1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G D [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19034_01 : ~halts (TM_from_str "1RB0RE_1LC0RE_1RA0LD_1LA0LG_0LF1RC_1LB---_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1LA0RD_1RA0RG_0RF1LC_1RB---_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B G [1] [1] [0;1;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19034_02 : ~halts (TM_from_str "1RB0RE_1LC0RE_1RD1LC_0LF0LE_0LC1LD_1LG0RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LE_1LD1RC_0RF0RE_0RC1RD_1RG0LA_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=- *)
Lemma sbc7_19034_03 : ~halts (TM_from_str "1RB0RE_1LC0RF_---0LD_1LE1LG_1RB1RE_1RA0LB_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=- *)
Lemma sbc7_19034_04 : ~halts (TM_from_str "1RB0RE_1LC0RF_---0LD_1LE1LG_1RB1RE_1RA0LB_0RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=- *)
Lemma sbc7_19034_05 : ~halts (TM_from_str "1RB0RE_1LC0RF_---0LD_1LE1LG_1RB1RE_1RA0LB_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=- *)
Lemma sbc7_19034_06 : ~halts (TM_from_str "1RB0RE_1LC0RF_---0LD_1LE1LG_1RB1RE_1RA1LG_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19034_07 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LD0LC_1RE1RB_0RA---_1RG0LB_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19034_08 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LD0LC_1RE1RB_0RA---_1RG0LC_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_19034_09 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LF0LD_0LE0LF_1RA---_1RE0LG_1LC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E A [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_19034_10 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LF0LD_1RE0LF_1RA---_1RE0LG_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E A [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_19034_11 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LF0LD_1RE0LF_1RA---_1RE0LG_1LC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E A [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19034_12 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LG0LD_1LE0LB_0RB0LE_1RA1RA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19034_13 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LG0LD_1RE1LG_1RB---_1RA0LB_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19034_14 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LG0LD_1RE1LG_1RB---_1RA0LB_0RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.
