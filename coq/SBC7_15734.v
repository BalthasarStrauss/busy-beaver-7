(* SBC7_15734.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15734) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15734_00 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LD1RE_0LA1RB_0RF---_1RA0RB_0LG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15734_01 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LD1RE_0LA1RB_0RF1RF_0LA0RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15734_02 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LD1RE_0LA1RB_1RF---_1RA1LA_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_15734_03 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LD1RE_0LA1RF_0RD1LE_0RB0LA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_15734_04 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LD1RE_0LA1RF_0RD1LE_0RB0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15734_05 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LD1RE_1RA0LE_1RF0LF_0RC0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_15734_06 : ~halts (TM_from_str "1RB1LD_0RC0RG_1LD1RF_0LE0RE_0LA1LE_0RB0RD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [0;1] [1] [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15734_07 : ~halts (TM_from_str "1RB1LD_0RC0RG_1RD0LD_0LE0RA_1LA0LF_0RD1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_1LD0RD_0RE0LA_1RA0RF_0LD1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15734_08 : ~halts (TM_from_str "1RB1LD_0RC0RG_1RD1LC_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15734_09 : ~halts (TM_from_str "1RB1LD_0RC1LA_0LD1LE_0LA1RF_0RD0RC_1RE0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15734_10 : ~halts (TM_from_str "1RB1LD_0RC1LA_0LD1RE_0LA0RB_0RF0RG_1RA1RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D E C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15734_11 : ~halts (TM_from_str "1RB1LD_0RC1LA_0LD1RE_0LA0RB_0RF0RG_1RA1RC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15734_12 : ~halts (TM_from_str "1RB1LD_0RC1LA_0LD1RE_0LA0RB_0RF0RG_1RA1RC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15734_13 : ~halts (TM_from_str "1RB1LD_0RC1LA_0LD1RE_0LA1LB_1RF0RG_0RA0RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15734_14 : ~halts (TM_from_str "1RB1LD_0RC1LA_0LD1RE_0LA1LB_1RF0RG_1LC0RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
