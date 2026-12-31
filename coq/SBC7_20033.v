(* SBC7_20033.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20033) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20033_00 : ~halts (TM_from_str "1RB1RB_0LC0RD_1RD0LD_0RE1LB_1LB1RF_0RB1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20033_01 : ~halts (TM_from_str "1RB1RB_0LC0RD_1RD0LD_0RE1LB_1LC1RF_0RB1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20033_02 : ~halts (TM_from_str "1RB1RB_0LC0RE_1RE1LD_1LB1RE_0RD0LF_0LG0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0LE_1LE1RD_1RB1LE_0LD0RF_0RG0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_20033_03 : ~halts (TM_from_str "1RB1RB_0LC0RF_0LD1RD_1LE---_1RF0LC_0RA1RG_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_20033_04 : ~halts (TM_from_str "1RB1RB_0LC0RF_1LE1RD_0RB0LC_1RF0LD_1RA1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20033_05 : ~halts (TM_from_str "1RB1RB_0LC0RF_1RD1LB_0RE0LG_1LB1RC_0RD0LE_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20033_06 : ~halts (TM_from_str "1RB1RB_0LC0RF_1RF0LD_0RE1LB_1LB1RG_0RE---_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20033_07 : ~halts (TM_from_str "1RB1RB_0LC0RG_0RA0LD_1LE---_1LF0LB_1LC0RG_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0LG_0LA0RD_1RE---_1RF0RB_1RC0LG_1LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20033_08 : ~halts (TM_from_str "1RB1RB_0LC0RG_0RA0LD_1LE---_1LF0LB_1LC0RG_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0LG_0LA0RD_1RE---_1RF0RB_1RC0LG_1LF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20033_09 : ~halts (TM_from_str "1RB1RB_0LC0RG_1RD0LD_0RE0LF_1LB1RC_0RE1LA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20033_10 : ~halts (TM_from_str "1RB1RB_0LC0RG_1RD0LD_0RE1LB_1LB1RF_0RB0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20033_11 : ~halts (TM_from_str "1RB1RB_0LC0RG_1RD0LD_0RE1LF_1LB1RC_0LA0RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_20033_12 : ~halts (TM_from_str "1RB1RB_0LC1LB_1LF1LD_1RC1RE_0LA0RF_0RD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1RB_1RF1RD_1LC1LE_0RA0LF_0LD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_20033_13 : ~halts (TM_from_str "1RB1RB_0LC1LB_1LF1LD_1RC1RE_0RB0RF_0RD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1RB_1RF1RD_1LC1LE_0LB0LF_0LD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_20033_14 : ~halts (TM_from_str "1RB1RB_0LC1LB_1LF1LD_1RE0LF_0RB0RF_0RD0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1RB_1RF1RD_1LE0RF_0LB0LF_0LD0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D C A [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.
