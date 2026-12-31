(* SBC7_14084.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14084) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10010 d1=00010 d1a=- *)
Lemma sbc7_14084_00 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1LA_0LC0RG_0LC0LF_1LD1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1RA_0RC0LG_0RC0RF_1RD1RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [0] [0] [1;0;0;1;0] [0;0;0;1;0] [0;1;1;1;0] (@nil Sym) [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10010 d1=00010 d1a=- *)
Lemma sbc7_14084_01 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1LA_0LC0RG_0LC0LF_1LD1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1RA_0RC0LG_0RC0RF_1RD1RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [0] [0] [1;0;0;1;0] [0;0;0;1;0] [0;1;1;1;0] (@nil Sym) [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10010 d1=00010 d1a=- *)
Lemma sbc7_14084_02 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1LA_0LC0RG_0LC0LF_1LE1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1RA_0RC0LG_0RC0RF_1RE1RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0] [0] [1;0;0;1;0] [0;0;0;1;0] [0;1;1;1;0] (@nil Sym) [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10010 d1=00010 d1a=- *)
Lemma sbc7_14084_03 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1LA_0LC0RG_0LC0LF_1RA1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1RA_0RC0LG_0RC0RF_1LA1RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [0] [0] [1;0;0;1;0] [0;0;0;1;0] [0;1;1;1;0] (@nil Sym) [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14084_04 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1LD_1RE1LF_1LF0RA_1RF0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14084_05 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1LE_1LC---_1RA0RF_1LG0LD_0LE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14084_06 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1LG_1LA1RF_0LA1RD_0RC0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14084_07 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1RD_1RE0LF_1LD1RG_---1LG_0RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G G A [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14084_08 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1RD_1RE1RG_0LA1RF_1LA---_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14084_09 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1RF_0LA0RA_1LC1RE_---1LA_0RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14084_10 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1RF_1LD0RA_1LC1RE_---1LA_0RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14084_11 : ~halts (TM_from_str "1RB0LE_1RC1LA_0LC0RD_1RE0RG_1LB1RF_0RA0RB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14084_12 : ~halts (TM_from_str "1RB0LE_1RC1LA_0LC0RD_1RE1RC_1LB1RF_0RA1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14084_13 : ~halts (TM_from_str "1RB0LE_1RC1LA_0LD0RC_1RE1LA_0RF0LG_1LC0RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RA_0RD0LC_1LE1RA_0LF0RG_1RC0LC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14084_14 : ~halts (TM_from_str "1RB0LE_1RC1LA_0LD1LE_1RE1LA_0RF0LG_1LC0RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1RA_0RD1RE_1LE1RA_0LF0RG_1RC0LC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
