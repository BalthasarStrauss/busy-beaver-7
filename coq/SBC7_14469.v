(* SBC7_14469.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14469) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14469_00 : ~halts (TM_from_str "1RB0RA_0RC0LD_0LD0RG_1RE0LE_1RF1LC_1LB0LA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_14469_01 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD---_1LE1RE_1RF0LE_0LG1LA_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD---_1RE1LE_1LF0RE_0RG1RA_1RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E F [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14469_02 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD0LG_0LE1LG_1RB1LF_0LB1RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD0RG_0RE1RG_1LB1RF_0RB1LB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14469_03 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD0LG_0LE1RF_0RF1LC_0LA0LB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD0RG_0RE1LF_0LF1RC_0RA0RB_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14469_04 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD1LG_0LE---_1RB1LF_0LB1RG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD1RG_0RE---_1LB1RF_0RB1LG_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14469_05 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD1RB_0LE1LG_1RB1LF_0LB1LA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD1LB_0RE1RG_1LB1RF_0RB1RA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14469_06 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD1RB_0LE1LG_1RB1LF_0LB1RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD1LB_0RE1RG_1LB1RF_0RB1LB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14469_07 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD1RG_0LE---_1RB1LF_0LB1LB_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD1LG_0RE---_1LB1RF_0RB1RB_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14469_08 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD1RG_0LE---_1RB1LF_0LB1RG_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD1LG_0RE---_1LB1RF_0RB1LG_0LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14469_09 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD1RG_0LE---_1RG1LF_0LB0RC_0RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RD_1RD1LG_0RE---_1LG1RF_0RB0LC_0LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14469_10 : ~halts (TM_from_str "1RB0RA_0RC0LE_0LD0RE_1RE0LB_1RF1RG_1LD0LA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14469_11 : ~halts (TM_from_str "1RB0RA_0RC0LE_0LD0RG_1RE0LB_1RF0LE_1LD0LA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14469_12 : ~halts (TM_from_str "1RB0RA_0RC0LE_0LD0RG_1RE0LB_1RF0LG_1LD0LA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14469_13 : ~halts (TM_from_str "1RB0RA_0RC0LE_0LD0RG_1RE0LB_1RF1LD_1LD0LA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14469_14 : ~halts (TM_from_str "1RB0RA_0RC0LE_0LD1RF_0LE0RB_1RA1LC_1LE0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [1] [0;1;0] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.
