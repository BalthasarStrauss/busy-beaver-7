(* SBC7_12595.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12595) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12595_00 : ~halts (TM_from_str "1RB0LC_1RC---_1RD0LD_0RE1RF_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12595_01 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA1RC_1LE---_1RF0RF_0LB1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12595_02 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD1RG_0LG1LE_0RA1LF_0RD---_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12595_03 : ~halts (TM_from_str "1RB0LC_1RC1LA_0RD0LF_1LE0RE_0LB0RE_0LG---_1RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1RA_0LD0RF_1RE0LE_0RB0LE_0RG---_1LE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12595_04 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA1RC_1LB1RE_0RA0RF_1RG0RD_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_12595_05 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LB1LE_0RE0LC_1LG0RF_0LA0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C E [0] [1] [1;1;0] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12595_06 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA1RF_1RD---_1LF0RG_1RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12595_07 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_1LA---_1LB1RF_0RA0RG_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12595_08 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_1LA1RF_1LC---_0RA0RG_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12595_09 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD---_0LE1RF_0LB1LE_0RA0RG_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12595_10 : ~halts (TM_from_str "1RB0LD_0LC---_0LD1RD_0RE0RB_1LF1RG_0LA0RD_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12595_11 : ~halts (TM_from_str "1RB0LD_0LC0RC_0RE1RD_0RE0RG_1LF1RA_0LA---_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12595_12 : ~halts (TM_from_str "1RB0LD_0LC0RD_0RG1RD_0RE0LC_1LF1RA_0LA---_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_12595_13 : ~halts (TM_from_str "1RB0LD_0LC0RD_1RC1LA_1LE0RF_1LA0LG_1RB0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LD_1LC1RA_1RE0LF_1RA0RG_1LB0RC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12595_14 : ~halts (TM_from_str "1RB0LD_0LC0RF_1RD0RB_0RE1LF_1LF1RA_0LA1RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
