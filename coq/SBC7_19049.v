(* SBC7_19049.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19049) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19049_00 : ~halts (TM_from_str "1RB0RE_1LC1RD_1RD0LB_1LG1RE_1LD1RF_0RC0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19049_01 : ~halts (TM_from_str "1RB0RE_1LC1RD_1RF0LD_1RE0LF_0RB1LG_0RB1LC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19049_02 : ~halts (TM_from_str "1RB0RE_1LC1RD_1RF0LD_1RE0LF_0RB1LG_1RB1LC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19049_03 : ~halts (TM_from_str "1RB0RE_1LC1RE_---0LD_1LA1RD_1RF0LF_1LC1RG_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19049_04 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LD0LC_1LA1LF_0RB0RC_0LC0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_0RD0RC_1RA1RF_0LB0LC_0RC0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19049_05 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RA0LD_1LA0LG_1RF1LF_1RC1RC_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19049_06 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RA0LD_1LA1LC_1RF1LF_1LG1RC_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19049_07 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RB0LD_1LC0LD_1LA1RF_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19049_08 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RB0LD_1LC1RB_1RF1RG_0RC0RE_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19049_09 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RB0LD_1LC1RD_1RF1RG_0RC0RE_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19049_10 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RC1RD_1LB0LE_1LG1RF_0RD0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19049_11 : ~halts (TM_from_str "1RB0RE_1LC1RF_---1LD_0LE1LD_1RA1RF_0RG0RA_1LG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19049_12 : ~halts (TM_from_str "1RB0RE_1LC1RF_---1RD_0LE1LD_1RA1RF_0RG0RA_1LG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19049_13 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1LE0LA_1LF0RG_0RB1LG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_0RD0RC_1RE0RA_1RF0LG_0LB1RG_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19049_14 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1LE0LA_1LF1LF_0RB1LG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_0RD0RC_1RE0RA_1RF1RF_0LB1RG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
