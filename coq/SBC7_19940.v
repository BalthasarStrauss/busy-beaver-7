(* SBC7_19940.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19940) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19940_00 : ~halts (TM_from_str "1RB1LG_0LC1LE_0LD1RD_0RE0LE_1LF0RG_0LA---_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RE_0RD1LD_0LE0RE_1RF0LG_0RA---_1RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E G [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19940_01 : ~halts (TM_from_str "1RB1LG_0LC1LE_1LD0LC_1LA0LA_1LC0RF_1RE1LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RE_1RD0RC_1RA0RA_1RC0LF_1LE1RF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19940_02 : ~halts (TM_from_str "1RB1LG_0LC1LE_1LD0LC_1LA0LE_1RF0RB_1LC0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RE_1RD0RC_1RA0RE_1LF0LB_1RC0LE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19940_03 : ~halts (TM_from_str "1RB1LG_0LC1LF_---0LD_1RE1LB_1RA0RF_1LG1RE_0LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F E [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_19940_04 : ~halts (TM_from_str "1RB1LG_0LC1RA_0LF0RD_1RE---_0RB0LE_0LD1LG_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LA_0RF0LD_1LE---_0LB0RE_0RD1RG_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19940_05 : ~halts (TM_from_str "1RB1LG_0LC1RA_1RD0LD_0RE0RF_1LB1RC_0LE---_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19940_06 : ~halts (TM_from_str "1RB1LG_0LC1RD_---0RD_0LE0LG_1LA0RF_1RE1LF_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1LD_---0LD_0RE0RG_1RA0LF_1LE1RF_1RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19940_07 : ~halts (TM_from_str "1RB1LG_0LC1RD_0LF0RD_1RE0RB_1RC0LC_1LA1RF_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19940_08 : ~halts (TM_from_str "1RB1LG_0LC1RD_1LB0LD_1RE0LA_0RF0RC_0RB0RE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19940_09 : ~halts (TM_from_str "1RB1LG_0LC1RD_1LB0LD_1RE0LA_0RF0RC_0RB0RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19940_10 : ~halts (TM_from_str "1RB1LG_0LC1RD_1LB0LD_1RE0LA_0RF1LF_0RB0RE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19940_11 : ~halts (TM_from_str "1RB1LG_0LC1RD_1LB0LD_1RE0LA_0RF1LF_0RB0RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19940_12 : ~halts (TM_from_str "1RB1LG_0LC1RD_1LB0LD_1RE0LA_0RF1LF_0RB0RE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19940_13 : ~halts (TM_from_str "1RB1LG_0LC1RD_1LB0LD_1RE0LA_0RF1LF_0RB0RE_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19940_14 : ~halts (TM_from_str "1RB1LG_0LC1RD_1LB0LD_1RE0LA_0RF1LF_0RB0RE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
