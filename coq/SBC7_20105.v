(* SBC7_20105.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20105) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20105_00 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RF0LD_0RA1LE_0LC---_0LG1RF_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20105_01 : ~halts (TM_from_str "1RB1RC_1LA1LD_1RG0RB_---1RE_0LC0LF_0RA1LE_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20105_02 : ~halts (TM_from_str "1RB1RC_1LA1LE_0LB1RD_0RE---_0LF0RC_0RG1LF_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RE_0RB1LD_0LE---_0RF0LC_0LG1RF_1RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_20105_03 : ~halts (TM_from_str "1RB1RC_1LA1LE_0LB1RD_0RE1LG_1LF0RC_0LA0LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RE_0RB1LD_0LE1RG_1RF0LC_0RA0RD_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20105_04 : ~halts (TM_from_str "1RB1RC_1LA1LF_---1LD_0RF0RE_0LB1RD_1LG0LA_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RF_---1RD_0LF0LE_0RB1LD_1RG0RA_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20105_05 : ~halts (TM_from_str "1RB1RC_1LA1LF_---1LD_0RF0RE_0LB1RD_1LG0LA_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RF_---1RD_0LF0LE_0RB1LD_1RG0RA_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20105_06 : ~halts (TM_from_str "1RB1RC_1LA1LF_0RG0RD_1RE1RC_0LB---_1LG0LE_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20105_07 : ~halts (TM_from_str "1RB1RC_1LA1LG_0LB1RD_0RE0LF_1LF0RC_0LB---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RG_0RB1LD_0LE0RF_1RF0LC_0RB---_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20105_08 : ~halts (TM_from_str "1RB1RC_1LA1RE_0LE0LD_1LC1RD_0RF0RG_1RB0RC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20105_09 : ~halts (TM_from_str "1RB1RC_1LA1RE_0RE0LD_1LA1LC_1RG0RF_0LC---_1LC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20105_10 : ~halts (TM_from_str "1RB1RC_1LA1RE_0RE0LD_1LA1LC_1RG0RF_1RG---_1LC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20105_11 : ~halts (TM_from_str "1RB1RC_1LA1RE_1RB0LD_1LC1RD_1RF0RG_0RC0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20105_12 : ~halts (TM_from_str "1RB1RC_1LA1RE_1RB0LD_1LC1RD_1RF1RG_0RC0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20105_13 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LE1LD_1RA0LC_1RD1RA_0RE0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20105_14 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RE0LD_1LA1LC_1RG0RF_1RG---_1LC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
