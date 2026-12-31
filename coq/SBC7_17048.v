(* SBC7_17048.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17048) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17048_00 : ~halts (TM_from_str "1RB1RE_0RC1LG_1LD1RF_0LA0RB_0LE0LB_0RD1RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17048_01 : ~halts (TM_from_str "1RB1RE_0RC1LG_1LD1RF_0LA0RB_0LF---_0RD0LB_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17048_02 : ~halts (TM_from_str "1RB1RE_0RC1LG_1LD1RF_0LA0RB_0LF---_1RB0LB_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17048_03 : ~halts (TM_from_str "1RB1RE_0RC1LG_1LD1RF_0LA0RB_0LF0LA_0RD1LA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17048_04 : ~halts (TM_from_str "1RB1RE_0RC1LG_1LD1RF_0LA0RB_0LF0LF_0RD1LA_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17048_05 : ~halts (TM_from_str "1RB1RE_0RC1LG_1LD1RF_0LA0RB_1LC0LF_0RD1LA_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17048_06 : ~halts (TM_from_str "1RB1RE_0RC1LG_1RD0LG_1LE1RA_---0LF_1LC0RA_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17048_07 : ~halts (TM_from_str "1RB1RE_0RC1LG_1RD1RA_0LA1RF_1LD---_0RE0LF_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17048_08 : ~halts (TM_from_str "1RB1RE_0RC1LG_1RD1RA_0LA1RF_1LD0RB_0RE0LF_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17048_09 : ~halts (TM_from_str "1RB1RE_0RC1RA_1LD0LG_0LA1RB_0LF---_0RD1LC_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LA_1RD0RG_0RA1LB_0RF---_0LD1RC_0LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=10011 d1=10010 d1a=1 *)
Lemma sbc7_17048_10 : ~halts (TM_from_str "1RB1RE_0RC1RA_1LD0RA_1LA0LC_0RF0LD_0LB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [0;0] [1] [1;0;0;1;1] [1;0;0;1;0] [0;0;1;0;1] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=10011 d1=10010 d1a=1 *)
Lemma sbc7_17048_11 : ~halts (TM_from_str "1RB1RE_0RC1RA_1LD0RA_1LA0LC_0RF0LD_0LB1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [0;0] [1] [1;0;0;1;1] [1;0;0;1;0] [0;0;1;0;1] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=10011 d1=10010 d1a=1 *)
Lemma sbc7_17048_12 : ~halts (TM_from_str "1RB1RE_0RC1RA_1LD0RA_1LA0LC_0RF0LD_0RD0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [0;0] [1] [1;0;0;1;1] [1;0;0;1;0] [0;0;1;0;1] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=10011 d1=10010 d1a=1 *)
Lemma sbc7_17048_13 : ~halts (TM_from_str "1RB1RE_0RC1RA_1LD0RA_1LA0LC_0RF0LD_0RD0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [0;0] [1] [1;0;0;1;1] [1;0;0;1;0] [0;0;1;0;1] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=10011 d1=10010 d1a=1 *)
Lemma sbc7_17048_14 : ~halts (TM_from_str "1RB1RE_0RC1RA_1LD0RA_1LA0LC_0RF0LD_0RD1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [0;0] [1] [1;0;0;1;1] [1;0;0;1;0] [0;0;1;0;1] [1] [1;0;1;1] 15000%N. Qed.
