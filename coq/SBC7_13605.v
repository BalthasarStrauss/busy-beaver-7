(* SBC7_13605.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13605) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13605_00 : ~halts (TM_from_str "1RB0LD_0LC0LF_0LA1RD_0RE1RC_1LC1RA_0RE0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13605_01 : ~halts (TM_from_str "1RB0LD_0LC0LF_0LA1RD_0RE1RG_1LC1RA_0RD0RF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13605_02 : ~halts (TM_from_str "1RB0LD_0LC0LF_0RE1RD_0RE1RF_1LF1RA_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13605_03 : ~halts (TM_from_str "1RB0LD_0LC0LF_0RG1RD_0RE1RF_1LF1RA_0LA0RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13605_04 : ~halts (TM_from_str "1RB0LD_0LC0LF_1LA0RD_1RE0RB_1RC0LC_---1LG_1RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13605_05 : ~halts (TM_from_str "1RB0LD_0LC0LF_1LB1RD_0RE1RG_1RC0RE_0LA0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13605_06 : ~halts (TM_from_str "1RB0LD_0LC0LF_1RB1RD_0RE1RF_1LF1RC_0LA0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13605_07 : ~halts (TM_from_str "1RB0LD_0LC0LF_1RD0RB_0RE1RF_1LF1RA_0LA0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13605_08 : ~halts (TM_from_str "1RB0LD_0LC0LG_0RD1RD_0RE1RF_1LF1RA_0LA---_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13605_09 : ~halts (TM_from_str "1RB0LD_0LC0LG_1RB1RD_0RE1RF_1LF1RC_0LA---_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13605_10 : ~halts (TM_from_str "1RB0LD_0LC0LG_1RC0RD_1RE---_1LF0RG_1RB1LA_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0RG_1LC0LD_1LE---_1RF0LG_1LB1RA_0RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13605_11 : ~halts (TM_from_str "1RB0LD_0LC0LG_1RD0RB_0RE1RF_1LF1RA_0LA---_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13605_12 : ~halts (TM_from_str "1RB0LD_0LC0LG_1RE1LD_1LB0RF_0RD1LA_0LC1RE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0RG_1LE1RD_1RB0LF_0LD1RA_0RC1LE_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_13605_13 : ~halts (TM_from_str "1RB0LD_0LC0RA_0LE1RD_1LB1RE_1RF1RA_0RG---_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E F [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13605_14 : ~halts (TM_from_str "1RB0LD_0LC0RA_0LE1RD_1LB1RE_1RF1RB_0RG---_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
