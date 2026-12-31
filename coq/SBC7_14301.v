(* SBC7_14301.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14301) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14301_00 : ~halts (TM_from_str "1RB0LF_1RC1RC_1LD1LE_0LG0LC_0LA0RE_0LC1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LC_1RD1RE_0RG0RC_0RA0LE_0RC1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat E E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14301_01 : ~halts (TM_from_str "1RB0LF_1RC1RC_1LD1LE_0LG0LC_0LA0RE_0LC1RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LC_1RD1RE_0RG0RC_0RA0LE_0RC1LB_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C C A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14301_02 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD0LC_1LE1RG_1LC1RF_0RF0RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_14301_03 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD0RC_0RE1LF_1LC0RG_1LC0LA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B D [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_14301_04 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD1RG_1LE0RB_0LD0LA_0LC1RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_14301_05 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD1RG_1LE0RB_0LD0LA_0LC1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14301_06 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD---_1RE1RG_0LF0RD_1LA1RF_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14301_07 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD---_1RE1RG_1LA0RD_1LA1RE_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14301_08 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD---_1RE1RG_1LA0RD_1LA1RF_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14301_09 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD0LC_1LE1RF_0LB1RC_1RA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14301_10 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD0LF_1RE1LG_1LC0RA_1LA1RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14301_11 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LB---_1RG1RE_0LA0LG_1LA1RF_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14301_12 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LB0LD_0RG1RE_1LA---_0RA1LG_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14301_13 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LB0RA_---1RE_1LA0RG_0LA1RE_1LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14301_14 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LB0RA_---1RE_1LA0RG_0LA1RE_1LB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
