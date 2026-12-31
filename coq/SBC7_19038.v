(* SBC7_19038.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19038) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19038_00 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB0LD_0LE0LD_0RB1RG_1RA0LD_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19038_01 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB0LD_0LE0LD_0RB1RG_1RA0LG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19038_02 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB0LD_0LE1LD_0RB1RG_1RA1RC_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19038_03 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB0LD_0RE0LB_1LB0RB_1RG1RA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C F E [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_19038_04 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB0LD_1LE1LG_0RB0LB_1RA0LB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_19038_05 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB0LD_1LE1RG_0RB0LB_1RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19038_06 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB1LD_1LE---_0LB0LG_1RB1LA_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1LB1RD_1RE---_0RB0RG_1LB1RA_1RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19038_07 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB1LD_1LE---_0LB0LG_1RB1LC_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1LB1RD_1RE---_0RB0RG_1LB1RC_1RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19038_08 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB1LD_1LE---_0LB0LG_1RB1LF_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1LB1RD_1RE---_0RB0RG_1LB1RF_1RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19038_09 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB1LD_1LE1LG_0LB0LD_1RB1LA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1LB1RD_1RE1RG_0RB0RD_1LB1RA_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19038_10 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RB1LD_1LE1RG_0LB0LD_1RB1LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1LB1RD_1RE1LG_0RB0RD_1LB1RA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19038_11 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RD0LC_0LE0RF_0RB1LC_1RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19038_12 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RE0LD_0LC---_0LF1RB_1RG1LG_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_1LE0RD_0RC---_0RF1LB_1LG1RG_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19038_13 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RE0LD_1LC0LB_0RB0RF_1RA1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19038_14 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RE0LD_1LC1RG_0RB0RF_1RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
