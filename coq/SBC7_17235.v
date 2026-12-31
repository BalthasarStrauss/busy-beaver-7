(* SBC7_17235.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17235) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17235_00 : ~halts (TM_from_str "1RB1RG_0LC0LA_0RF1RD_0RE---_1LF1RC_1LA0RD_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17235_01 : ~halts (TM_from_str "1RB1RG_0LC0LA_0RF1RD_0RE---_1LF1RC_1LA0RG_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17235_02 : ~halts (TM_from_str "1RB1RG_0LC0LA_0RF1RD_1RE---_1LF1RC_1LA0RG_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_17235_03 : ~halts (TM_from_str "1RB1RG_0LC0LA_1RE0LD_1LB---_1LF0RE_0RA1LG_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RA_1LE0RD_1RB---_1RF0LE_0LA1RG_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G D A [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17235_04 : ~halts (TM_from_str "1RB1RG_0LC0LC_0RF1RD_0RE---_1LF1RC_1LA0RD_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17235_05 : ~halts (TM_from_str "1RB1RG_0LC0LC_0RF1RD_0RE---_1LF1RC_1LA0RG_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_17235_06 : ~halts (TM_from_str "1RB1RG_0LC0LC_1RE1LD_1LB0LF_0RF1RC_0RA0RE_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C E [1] [1] [0;1;1] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_17235_07 : ~halts (TM_from_str "1RB1RG_0LC0LD_0LE0RD_1LB1RF_1RF0RD_1LD1RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_17235_08 : ~halts (TM_from_str "1RB1RG_0LC0LD_0LE0RD_1LB1RF_1RF0RD_1RA0LD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_17235_09 : ~halts (TM_from_str "1RB1RG_0LC0LD_0LE0RD_1LB1RF_1RF0RD_1RA1RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17235_10 : ~halts (TM_from_str "1RB1RG_0LC0LD_0RD1RD_0RE0RC_1LF1RA_0LA0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17235_11 : ~halts (TM_from_str "1RB1RG_0LC0LD_0RF1RD_0RE1RG_1LF1RC_0LA0RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D C D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17235_12 : ~halts (TM_from_str "1RB1RG_0LC0LD_1LD0RC_0LE0RE_1RA1LF_0LA1LD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RD_1RD0LC_0RE0LE_1LA1RF_0RA1RD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17235_13 : ~halts (TM_from_str "1RB1RG_0LC0LD_1LE1LD_1LE0RE_1RF1LB_---0RA_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RD_1RE1RD_1RE0LE_1LF1RB_---0LA_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17235_14 : ~halts (TM_from_str "1RB1RG_0LC0LE_1LE0RD_1RE---_0RF1LG_0LC1RA_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RE_1RE0LD_1LE---_0LF1RG_0RC1LA_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E G [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
