(* SBC7_18802.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18802) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18802_00 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD---_0RE0LD_1RF0RD_0RA0RE_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18802_01 : ~halts (TM_from_str "1RB0LG_1RC1RE_1RD1LF_1LB---_0RF0LF_0RA1LA_1LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18802_02 : ~halts (TM_from_str "1RB0LG_1RC1RE_1RD1LF_1LB---_0RF0LF_0RA1LA_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18802_03 : ~halts (TM_from_str "1RB0LG_1RC1RF_0LD---_1RB0LE_1LD1RE_1RG1RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_18802_04 : ~halts (TM_from_str "1RB0LG_1RC1RF_0RD0RB_1LE0LF_0RB1LA_1LD0RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B C [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_18802_05 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD0RF_1LE0LD_1RB0LC_1RG---_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_18802_06 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD1LC_1LF0RE_1LA0RD_1RD0LA_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18802_07 : ~halts (TM_from_str "1RB0LG_1RC1RG_0LD---_0LB1LE_1LF0LC_1RB0RD_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18802_08 : ~halts (TM_from_str "1RB0LG_1RC1RG_0LD---_0RD1LE_1LF0LC_1RB0RD_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18802_09 : ~halts (TM_from_str "1RB0LG_1RC1RG_1RD---_1RE0LE_0LF0RG_1LA1RF_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C G [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18802_10 : ~halts (TM_from_str "1RB0RA_0LB1RC_0RD---_1LE1RF_0LF1RA_1RB0LG_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18802_11 : ~halts (TM_from_str "1RB0RA_0LC---_0LC1RD_0RE1LF_1LF1RG_0LG1RA_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18802_12 : ~halts (TM_from_str "1RB0RA_0LC---_0LE0LD_1LC0LA_1LF0RG_1RE1LD_1RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC---_0RE0RD_1RC0RA_1RF0LG_1LE1RD_1LE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18802_13 : ~halts (TM_from_str "1RB0RA_0LC---_0LE0LD_1LC0LA_1LF0RG_1RE1LD_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC---_0RE0RD_1RC0RA_1RF0LG_1LE1RD_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18802_14 : ~halts (TM_from_str "1RB0RA_0LC---_0LF0RD_0RE0LA_1LC1RF_1RD0LG_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
