(* SBC7_15312.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15312) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15312_00 : ~halts (TM_from_str "1RB1LA_1LC1LF_0RD0LD_1LE0RA_1LB0LG_---1RD_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1RF_0LD0RD_1RE0LA_1RB0RG_---1LD_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15312_01 : ~halts (TM_from_str "1RB1LA_1LC1LF_0RF0LD_1LE0RA_1LB0LG_---1RD_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1RF_0LF0RD_1RE0LA_1RB0RG_---1LD_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15312_02 : ~halts (TM_from_str "1RB1LA_1LC1LF_1RC0LD_1LE0RA_1LB0LG_---1RD_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1RF_1LC0RD_1RE0LA_1RB0RG_---1LD_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15312_03 : ~halts (TM_from_str "1RB1LA_1LC1LG_0LE1RD_1LE0LC_1RG0LF_1LD0RA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1RG_0RE1LD_1RE0RC_1LG0RF_1RD0LA_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15312_04 : ~halts (TM_from_str "1RB1LA_1LC1LG_0RF0LD_1LE0RA_1LB0LF_0LC1RB_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1RG_0LF0RD_1RE0LA_1RB0RF_0RC1LB_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15312_05 : ~halts (TM_from_str "1RB1LA_1LC1LG_1LF0RD_0RF0RE_1RC1RD_1RA0LB_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15312_06 : ~halts (TM_from_str "1RB1LA_1LC1RC_0LD0RB_0RG0LE_1RF1LA_1RD---_1LF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15312_07 : ~halts (TM_from_str "1RB1LA_1LC1RC_0RB1LD_1LE0RG_1LF0RF_1LB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LC_0LB1RD_1RE0LG_1RF0LF_1RB0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15312_08 : ~halts (TM_from_str "1RB1LA_1LC1RC_0RD1LD_1LE0RG_1LF0RF_1LB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LC_0LD1RD_1RE0LG_1RF0LF_1RB0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_15312_09 : ~halts (TM_from_str "1RB1LA_1LC1RD_---1LD_1RC0LE_1LF0RF_0RA0LG_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LD_---1RD_1LC0RE_1RF0LF_0LA0RG_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15312_10 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LB1LA_0RF0RE_0RD1RD_0RG0LG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15312_11 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LB1LA_0RF0RE_0RD1RD_0RG0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15312_12 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LB1RA_0RF0RE_0RD1RD_0RG0LD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15312_13 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LB1RA_0RF0RE_0RD1RD_0RG0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15312_14 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LB1RA_0RF0RE_0RD1RD_1LD0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
