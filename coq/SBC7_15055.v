(* SBC7_15055.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15055) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15055_00 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RF0LD_1LE1LG_0RF0LB_0RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15055_01 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RF0LD_1LE1RB_0RF0LG_0RA0LB_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15055_02 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RF0LD_1LE1RB_0RF0LG_0RA0LB_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15055_03 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RF0LD_1LE1RB_0RF1LG_0RA0LB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15055_04 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RF0LD_1LE1RE_0RF1LG_0RA0LB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15055_05 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RF0LD_1LE1RE_0RF1LG_0RA0LB_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_15055_06 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RF1RD_1RC1LE_0RA0LD_1RB1LG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15055_07 : ~halts (TM_from_str "1RB0RF_1LC1RF_---0LD_1LE1RB_1RB0LD_1LB1RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15055_08 : ~halts (TM_from_str "1RB0RF_1LC1RF_---0LD_1LE1RD_1RB0LD_1LB1RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15055_09 : ~halts (TM_from_str "1RB0RF_1LC1RF_---1RD_1RB0LE_1LD1RE_1LB1RG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_15055_10 : ~halts (TM_from_str "1RB0RF_1LC1RF_0LC0LD_1LE0RC_1RA0LG_1RE---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LF_0RC0RD_1RE0LC_1LA0RG_1LE---_1LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [1] [0] [0;1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15055_11 : ~halts (TM_from_str "1RB0RF_1LC1RF_0LD0LB_0RE0RG_1RF0RC_0LA1RD_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_15055_12 : ~halts (TM_from_str "1RB0RF_1LC1RF_0LF0LD_1LE0LG_1LA1LF_0RA0LB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LF_0RF0RD_1RE0RG_1RA1RF_0LA0RB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_15055_13 : ~halts (TM_from_str "1RB0RF_1LC1RF_0LF0LD_1LE1LG_1LA1LF_0RA0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LF_0RF0RD_1RE1RG_1RA1RF_0LA0RB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15055_14 : ~halts (TM_from_str "1RB0RF_1LC1RF_0RD0LB_1LA0RE_1LD---_1LC1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
