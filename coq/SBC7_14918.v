(* SBC7_14918.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14918) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14918_00 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RB1LD_1LE---_0LB0LG_1RB1LA_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_0LB1RD_1RE---_0RB0RG_1LB1RA_1RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14918_01 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RB1LD_1LE---_0LB0LG_1RB1LF_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_0LB1RD_1RE---_0RB0RG_1LB1RF_1RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14918_02 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RB1LD_1LE---_0LC0LG_1RB1LA_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_0LB1RD_1RE---_0RC0RG_1LB1RA_1RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14918_03 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RB1LD_1LE---_0LC0LG_1RB1LF_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_0LB1RD_1RE---_0RC0RG_1LB1RF_1RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14918_04 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RB1LD_1LE1RG_0LC0LD_1RB1LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_0LB1RD_1RE1LG_0RC0RD_1LB1RA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_14918_05 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RD0LD_1LE0LB_1RA1LA_0RE1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;1;1;1;0;1] [1;0;0;1;0;0] [0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_14918_06 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RD0LD_1LE0LB_1RA1LA_0RG1LC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;1;1;1;0;1] [1;0;0;1;0;0] [0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14918_07 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RE0LD_1LC1RD_0RB1LA_1RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_14918_08 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RF0LD_1LE0LB_1RA1LA_0RE1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;1;1;1;0;1] [1;0;0;1;0;0] [0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111011 d1a=111 *)
Lemma sbc7_14918_09 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RF0LD_1LE1LE_0LF0RF_1RG0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [1] [1;0;0] [1] [1;0;1;1;1;1] [1;1;1;0;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14918_10 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RF1LD_1LE---_0LC0LG_1RB1LA_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_0LF1RD_1RE---_0RC0RG_1LB1RA_1RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14918_11 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RF1LD_1LE---_0LC0LG_1RB1LF_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_0LF1RD_1RE---_0RC0RG_1LB1RF_1RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14918_12 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RF1LD_1LE1RG_0LC0LD_1RB1LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_0LF1RD_1RE1LG_0RC0RD_1LB1RA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_14918_13 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LB_0LE0LF_1RF0LG_0RA0LB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_14918_14 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LB_0LE1RB_1RC---_0RA1RG_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;0;0;1;0] 15000%N. Qed.
