(* SBC7_18779.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18779) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18779_00 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD0RD_0LE0LF_1RB1LC_0RE1LA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD0LD_0RE0RF_1LB1RC_0LE1RA_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18779_01 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD0RD_0LE0RF_1RB1LC_0LE1LA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD0LD_0RE0LF_1LB1RC_0RE1RA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_18779_02 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD0RF_0LE0LC_1RF0LC_1RG---_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18779_03 : ~halts (TM_from_str "1RB0LG_0RC1RF_1RD0LC_1LE---_0RA1LA_0RE0LE_1LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18779_04 : ~halts (TM_from_str "1RB0LG_0RC1RF_1RD0LC_1LE---_0RA1LA_0RE0LE_1LF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18779_05 : ~halts (TM_from_str "1RB0LG_0RC1RF_1RD1LG_1LE---_0RA1LA_0RE0LE_1LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=110011 d1=010011 d1a=- *)
Lemma sbc7_18779_06 : ~halts (TM_from_str "1RB0LG_1LB0LC_0LD0LA_1RE0LF_1RF---_0RG1RE_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E D [0] [1] [0;0;1] [1] [1;1;0;0;1;1] [0;1;0;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111001 d1=101001 d1a=1 *)
Lemma sbc7_18779_07 : ~halts (TM_from_str "1RB0LG_1LB0LC_0LD0LA_1RE1RF_1RF---_0RG0RC_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [0] [1] [0;1;0] [1] [1;1;1;0;0;1] [1;0;1;0;0;1] [0;1;0;0;1;0] [1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18779_08 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD0LA_0RE0RG_1LF1RC_0LC---_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18779_09 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LE_0RE0LF_0LA0RF_1LC1RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RE_0LE0RF_0RA0LF_1RC1LD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18779_10 : ~halts (TM_from_str "1RB0LG_1LB0LC_1RD1LE_0RE0RE_0LA0RF_1LC1RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB0RC_1LD1RE_0LE0LE_0RA0LF_1RC1LD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_18779_11 : ~halts (TM_from_str "1RB0LG_1LB1LC_1RD0LF_0LB0RE_0RB0RC_0LA0RC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB1RC_1LD0RF_0RB0LE_0LB0LC_0RA0LC_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_18779_12 : ~halts (TM_from_str "1RB0LG_1LB1LC_1RD0LF_0LB0RE_0RB0RC_0LA0RE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RB1RC_1LD0RF_0RB0LE_0LB0LC_0RA0LE_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18779_13 : ~halts (TM_from_str "1RB0LG_1LB1LC_1RD1RF_0RE1RD_1LF0RC_0LA---_0LD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18779_14 : ~halts (TM_from_str "1RB0LG_1LB1RC_1RF0RD_1LE1RF_0LD---_0RA0RC_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
