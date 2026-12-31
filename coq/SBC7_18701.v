(* SBC7_18701.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18701) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18701_00 : ~halts (TM_from_str "1RB0LF_0RC1RF_0LD0RD_1RE0LA_0LB---_0RG0LF_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18701_01 : ~halts (TM_from_str "1RB0LF_0RC1RF_1LD1RA_0RE1RG_0LA1LE_0RC1LD_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18701_02 : ~halts (TM_from_str "1RB0LF_0RC1RF_1RD0LD_0LE0RF_1LA1RE_1RC0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18701_03 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD---_0LD1RE_0RA0RG_1LA1RF_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18701_04 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD0RA_0LE0LF_0RA1LE_1LD0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18701_05 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD0RA_0LE0RC_0RA1LE_1LD0RA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18701_06 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD0RD_0LE0LF_1RB1LC_0RA0LD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LG_1RD0LD_0RE0RF_1LB1RC_0LA0RD_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18701_07 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD0RD_0LE0LF_1RB1LC_0RE0LD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LG_1RD0LD_0RE0RF_1LB1RC_0LE0RD_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18701_08 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD1RE_0LC---_0RA0RG_1LA1RF_1RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18701_09 : ~halts (TM_from_str "1RB0LF_0RC1RG_1RD0RB_1LE1RA_0LA0LE_0LB1LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18701_10 : ~halts (TM_from_str "1RB0LF_0RC1RG_1RD1RE_1LE0RB_1RD0LA_1RD0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F E B [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18701_11 : ~halts (TM_from_str "1RB0LF_1LB0LC_0RD---_1RE1LG_0RG0LA_0LD0LC_1LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_0LD---_1LE1RG_0LG0RA_0RD0RC_1RF0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18701_12 : ~halts (TM_from_str "1RB0LF_1LB0LC_1LA1RD_0RE0LB_1RB0RA_1LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1RA1LD_0LE0RB_1LB0LA_1RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18701_13 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD0LA_0RE0RG_0LA1RC_1RB1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18701_14 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD0LA_0RE0RG_0LA1RC_1RB1RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
