(* SBC7_13619.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13619) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13619_00 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RD0LB_1LA1LG_1RF1LG_0RB0RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13619_01 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RD0LB_1LA1RB_1RF0LB_0RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13619_02 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RD0LC_1LA0LA_1RF1RG_0RB0RF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13619_03 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RD0LC_1LA1LG_1RF0LA_0RB0RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13619_04 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RD0LC_1LA1LG_1RF0LB_0RB0RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13619_05 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RD0RB_1LA0LB_1RF1RC_0RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13619_06 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RD0RB_1LA0LB_1RF1RG_0RB0RF_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13619_07 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RD0RB_1LA0LD_1RF0LB_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13619_08 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RD1RD_1LA1LD_1RF0LB_0RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13619_09 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RE0LD_0RB1LG_0RF---_1RA1RD_0LD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13619_10 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RE0LD_1LA0LD_1RF---_1LC0RG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13619_11 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RE0LD_1LA1RB_1RF---_1LG0RG_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13619_12 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RE1RD_1LA0LD_1RF1RA_1RA0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13619_13 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RF1RD_1LE1RC_0LB0RA_0RG---_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13619_14 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RG0LD_1LE---_1RF0LB_1LA1RG_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LE_1LG0RD_1RE---_1LF0RB_1RA1LG_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
