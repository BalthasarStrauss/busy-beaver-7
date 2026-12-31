(* SBC7_19772.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19772) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19772_00 : ~halts (TM_from_str "1RB1LE_1LC0RE_0LA1RD_1LC0RB_1LF0RC_0LG---_0RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LE_0RA1LD_1RC0LB_1RF0LC_0RG---_0LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19772_01 : ~halts (TM_from_str "1RB1LE_1LC0RE_0LA1RD_1LC0RB_1LF0RC_0LG---_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LE_0RA1LD_1RC0LB_1RF0LC_0RG---_0LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19772_02 : ~halts (TM_from_str "1RB1LE_1LC0RE_0LA1RD_1LC0RB_1LF0RC_0LG---_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LE_0RA1LD_1RC0LB_1RF0LC_0RG---_0LD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19772_03 : ~halts (TM_from_str "1RB1LE_1LC0RE_0LA1RD_1LC0RB_1LF0RC_0LG---_0RD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LE_0RA1LD_1RC0LB_1RF0LC_0RG---_0LD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19772_04 : ~halts (TM_from_str "1RB1LE_1LC0RE_0LF1LD_0LE---_1RF1LB_0RA0LG_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LE_0RF1RD_0RE---_1LF1RB_0LA0RG_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=111 *)
Lemma sbc7_19772_05 : ~halts (TM_from_str "1RB1LE_1LC0RE_0LG1LD_1LE0RG_1RF1RF_0RB1RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19772_06 : ~halts (TM_from_str "1RB1LE_1LC0RE_0RA0LD_0RB1LG_0LF1RD_1RD1LB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LE_0LA0RD_0LB1RG_0RF1LD_1LD1RB_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19772_07 : ~halts (TM_from_str "1RB1LE_1LC0RE_0RD0LC_0LB1LA_1RA1RF_0LC0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19772_08 : ~halts (TM_from_str "1RB1LE_1LC0RE_1LD0LC_1RA0LC_0RF1RF_0LD0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19772_09 : ~halts (TM_from_str "1RB1LE_1LC0RE_1LG1LD_1LA---_0LF0RA_0RA0LC_1LF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LE_1RG1RD_1RA---_0RF0LA_0LA0RC_1RF1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19772_10 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LC0LB_0RF1RF_0LC0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19772_11 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LC0LD_0RF1RF_0LC0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19772_12 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LC0LG_0RF1RF_0LC0RA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19772_13 : ~halts (TM_from_str "1RB1LE_1LC0RE_1RB0LD_1LC1RF_1RA1RF_0LC0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19772_14 : ~halts (TM_from_str "1RB1LE_1LC0RF_---0LD_1LE0LD_0LF0LG_1RA0RE_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_---0RD_1RE0RD_0RF0RG_1LA0LE_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
