(* SBC7_15315.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15315) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15315_00 : ~halts (TM_from_str "1RB1LA_1LC1RF_0RA0LD_1LE---_0RA0LG_0LG1LE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LF_0LA0RD_1RE---_0LA0RG_0RG1RE_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15315_01 : ~halts (TM_from_str "1RB1LA_1LC1RF_0RA0LD_1LE---_0RA0LG_0LG1LE_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LF_0LA0RD_1RE---_0LA0RG_0RG1RE_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=101 d1=100 d1a=- *)
Lemma sbc7_15315_02 : ~halts (TM_from_str "1RB1LA_1LC1RF_0RA0LD_1LE1LG_1LB1LD_1RC0LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LF_0LA0RD_1RE1RG_1RB1RD_1LC0RG_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D E [0] [1] [1] [1] [1;0;1] [1;0;0] [1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15315_03 : ~halts (TM_from_str "1RB1LA_1LC1RF_0RD1LB_0RB1LE_1LF---_0RA0LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LF_0LD1RB_0LB1RE_1RF---_0LA0RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F D [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15315_04 : ~halts (TM_from_str "1RB1LA_1LC1RF_1LC1LD_1RC1LE_1LF---_0RA0LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LF_1RC1RD_1LC1RE_1RF---_0LA0RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15315_05 : ~halts (TM_from_str "1RB1LA_1LC1RF_1LE0LD_0LC---_0RA0LG_0LG1LE_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LF_1RE0RD_0RC---_0LA0RG_0RG1RE_1LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15315_06 : ~halts (TM_from_str "1RB1LA_1LC1RF_1LE0LD_1RE1LB_1RA1LG_---0RG_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15315_07 : ~halts (TM_from_str "1RB1LA_1LC1RF_1LF1LD_0LE---_0RB1LC_0RA0LG_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LF_1RF1RD_0RE---_0LB1RC_0LA0RG_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F E [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15315_08 : ~halts (TM_from_str "1RB1LA_1LC1RF_1LF1LD_0LE0RF_0RB0LG_0RA0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LF_1RF1RD_0RE0LF_0LB0RG_0LA0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F E [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15315_09 : ~halts (TM_from_str "1RB1LA_1LC1RF_1LF1LD_0LE0RF_0RB0LG_0RA0LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LF_1RF1RD_0RE0LF_0LB0RG_0LA0RD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F E [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15315_10 : ~halts (TM_from_str "1RB1LA_1LC1RF_1LF1LD_0LE0RF_0RB1LG_0RA0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LF_1RF1RD_0RE0LF_0LB1RG_0LA0RD_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F E [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15315_11 : ~halts (TM_from_str "1RB1LA_1LC1RF_1LF1LD_0LE0RG_0RB1LC_0RA0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LF_1RF1RD_0RE0LG_0LB1RC_0LA0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F E [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15315_12 : ~halts (TM_from_str "1RB1LA_1LC1RF_1LF1LD_0LE0RG_0RB1LC_1RB0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LF_1RF1RD_0RE0LG_0LB1RC_1LB0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F E [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15315_13 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RB0LD_1RE1LG_1RE1LA_1RC0RB_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15315_14 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RE0LD_1RE1LB_1RA1LB_---0RG_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.
