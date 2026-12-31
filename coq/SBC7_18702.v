(* SBC7_18702.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18702) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18702_00 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD0LA_0RE0RG_0LF1RC_1RB1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18702_01 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD0LA_0RE0RG_0LF1RC_1RB1RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18702_02 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD0LA_0RE1LG_0LA1RC_1RB0RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18702_03 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD0LA_0RE1LG_0LF1RC_1RB0RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18702_04 : ~halts (TM_from_str "1RB0LF_1LB0LC_1RD1LE_0RE0LA_1LF0RF_0LC0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB0RC_1LD1RE_0LE0RA_1RF0LF_0RC0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18702_05 : ~halts (TM_from_str "1RB0LF_1LB0RC_1RE0RD_1RE---_1LA0RF_1RC1LG_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18702_06 : ~halts (TM_from_str "1RB0LF_1LB0RC_1RE1RD_0LB---_1LA0RF_1RC1LG_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18702_07 : ~halts (TM_from_str "1RB0LF_1LB0RC_1RG0LD_0LE0RC_1RF---_1LA0LD_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100 d1=101 d1a=101 *)
Lemma sbc7_18702_08 : ~halts (TM_from_str "1RB0LF_1LB0RC_1RG1RD_0RB1RE_1RF1RA_1LA1LF_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B G [0] [0] [1] [0] [1;0;0] [1;0;1] [1;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18702_09 : ~halts (TM_from_str "1RB0LF_1LB1LC_1LD1RD_1LA0RE_0RA1LA_0LD1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1RC_1RD1LD_1RA0LE_0LA1RA_0RD1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18702_10 : ~halts (TM_from_str "1RB0LF_1LB1RC_---0RD_0LE0RE_1RF0LA_0RG0LF_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18702_11 : ~halts (TM_from_str "1RB0LF_1LB1RC_0RE0LD_0LG0RC_1RF---_1RD0LD_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E C [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=110 d1a=- *)
Lemma sbc7_18702_12 : ~halts (TM_from_str "1RB0LF_1LB1RC_0RE0LD_1LC1LA_0RB0RG_0LD---_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E C [0] [0] [0] [0] [1;0;0] [1;1;0] [0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18702_13 : ~halts (TM_from_str "1RB0LF_1LB1RC_1LE0RD_1LE1RA_0LA0LG_0RC1LE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_18702_14 : ~halts (TM_from_str "1RB0LF_1LB1RC_1RE0RD_1RE---_1LA0RF_1RC1LG_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.
