(* SBC7_13891.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13891) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13891_00 : ~halts (TM_from_str "1RB0LE_0RC0LE_1RD1RE_0RE0RF_0RF1RG_1LG0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13891_01 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD0RD_0LA0LG_0RF0RA_1LC0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD0LD_0RA0RG_0LF0LA_1RC0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13891_02 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD0RD_0LA0RF_1RC0RA_0LA1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD0LD_0RA0LF_1LC0LA_0RA1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13891_03 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD0RD_0LE1RB_0RF1LC_0LA0LG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD0LD_0RE1LB_0LF1RC_0RA0RG_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13891_04 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD0RF_0LA0LB_1RC0LG_0LA0RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD0LF_0RA0RB_1LC0RG_0RA0LD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13891_05 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD0RF_0LA0LB_1RC0LG_0LA0RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD0LF_0RA0RB_1LC0RG_0RA0LF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13891_06 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD0RF_0LA0LB_1RC0LG_0LA1LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD0LF_0RA0RB_1LC0RG_0RA1RB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13891_07 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD0RF_0LA0LB_1RC0LG_0LA1RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD0LF_0RA0RB_1LC0RG_0RA1LB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13891_08 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD0RF_0LA0LB_1RC0RA_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD0LF_0RA0RB_1LC0LA_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13891_09 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD0RF_0LA0LB_1RC0RA_0LA1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD0LF_0RA0RB_1LC0LA_0RA1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E F [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13891_10 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1LF_0LA---_0RC1RD_1RC0RG_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_13891_11 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RA_0LA---_0RC1LF_0LA1RG_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13891_12 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RA_0LA---_0RC1LF_0RA1RG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13891_13 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RA_0LA---_0RC1LF_0RA1RG_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13891_14 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RA_0LA---_0RC1LF_0RG0RF_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
