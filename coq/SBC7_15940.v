(* SBC7_15940.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15940) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15940_00 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA1RC_0LB1LG_1RC0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA1LC_0RB1RG_1LC0LA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15940_01 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA1RC_0LB1LG_1RC0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA1LC_0RB1RG_1LC0LA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15940_02 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA1RC_0LB1LG_1RC0RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA1LC_0RB1RG_1LC0LA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15940_03 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA1RC_0LB1LG_1RC0RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA1LC_0RB1RG_1LC0LA_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15940_04 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA1RC_0LB1LG_1RC0RA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA1LC_0RB1RG_1LC0LA_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15940_05 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA1RC_0LB1LG_1RC0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA1LC_0RB1RG_1LC0LA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15940_06 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA1RC_0LB1LG_1RC0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA1LC_0RB1RG_1LC0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15940_07 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA1RC_0LB1RB_0RA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA1LC_0RB1LB_0LA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15940_08 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA1RC_0LB1RE_0RA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA1LC_0RB1LE_0LA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15940_09 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA1RF_0LB0LF_0RG---_0RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA1LF_0RB0RF_0LG---_0LD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15940_10 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA1RF_0LB1LB_0RG---_0RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA1LF_0RB1RB_0LG---_0LD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15940_11 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA1RF_0LB1LD_0RG---_0RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA1LF_0RB1RD_0LG---_0LD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15940_12 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA1RF_0LB1LD_0RG---_0RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA1LF_0RB1RD_0LG---_0LD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15940_13 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA1RF_0LB1LD_0RG---_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA1LF_0RB1RD_0LG---_1RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15940_14 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0LF_0LA1RF_0LB1LF_0RG---_0RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD0RF_0RA1LF_0RB1RF_0LG---_0LD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
