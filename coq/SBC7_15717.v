(* SBC7_15717.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15717) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15717_00 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1LA_1LE1LB_0LF---_0LA0LE_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1RA_1RE1RB_0RF---_0RA0RE_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15717_01 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1LA_1LE1LB_0LF---_0LA0LG_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1RA_1RE1RB_0RF---_0RA0RG_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15717_02 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1LA_1LE1LG_0LF---_0LA0LE_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1RA_1RE1RG_0RF---_0RA0RE_0LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15717_03 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1LA_1LE1LG_0LF---_0LA0LE_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1RA_1RE1RG_0RF---_0RA0RE_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15717_04 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1LC_1LE1LA_0LF---_0LA0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1RC_1RE1RA_0RF---_0RA0RE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15717_05 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1LC_1LE1LA_0LF---_0LA0LG_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1RC_1RE1RA_0RF---_0RA0RG_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15717_06 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1LC_1LE1LG_0LF---_0LA0LE_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1RC_1RE1RG_0RF---_0RA0RE_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15717_07 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1LE_1LD1LB_0RF0LF_1LE0LA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1RE_1RD1RB_0LF0RF_1RE0RA_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15717_08 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1LG_1LE1LA_0LF---_0LA0LE_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1RG_1RE1RA_0RF---_0RA0RE_0LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15717_09 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1LG_1LE1LA_0LF---_0LA0LE_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1RG_1RE1RA_0RF---_0RA0RE_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15717_10 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1LG_1LE1LA_0LF---_0LA0LE_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1RG_1RE1RA_0RF---_0RA0RE_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15717_11 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1LG_1LE1LB_0LF---_0LA0LE_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1RG_1RE1RB_0RF---_0RA0RE_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15717_12 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1LG_1LE1LG_0LF---_0LA0LE_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1RG_1RE1RG_0RF---_0RA0RE_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15717_13 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1RA_1LE1LA_0LF---_0LA0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1LA_1RE1RA_0RF---_0RA0RE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15717_14 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1RA_1LE1LG_0LF---_0LA0LE_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1LA_1RE1RG_0RF---_0RA0RE_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
