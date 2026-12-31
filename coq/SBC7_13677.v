(* SBC7_13677.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13677) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13677_00 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RE_0LA1RC_0RG0RF_1RC0RB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13677_01 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RE_0LA1RC_1RG0RF_0LE0RB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13677_02 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RE_0LA1RC_1RG0RF_1RC0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13677_03 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RE_0LA1RC_1RG0RF_1RC0RB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13677_04 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RF_0LA1RE_0LB---_0RA0RG_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13677_05 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LD---_1LA1RE_1LA1RF_0RA0RG_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13677_06 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LD---_1LA1RE_1LA1RF_0RA0RG_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13677_07 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LD0RF_0LE1RG_1LB1LC_0LA1LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LC_1RD0LF_0RE1LG_1RB1RC_0RA1RB_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13677_08 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LD0RG_1RA1RE_0RF0LE_1LC1RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13677_09 : ~halts (TM_from_str "1RB0LD_0RC1RC_1RD---_1LA1RE_1LA0RF_1RD1RG_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13677_10 : ~halts (TM_from_str "1RB0LD_0RC1RC_1RD1RF_1LA1RE_1LA0RC_0RG0LE_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13677_11 : ~halts (TM_from_str "1RB0LD_0RC1RC_1RD1RF_1LA1RE_1LA0RC_0RG0LE_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13677_12 : ~halts (TM_from_str "1RB0LD_0RC1RC_1RD1RF_1LA1RE_1LA0RC_1RG0LE_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13677_13 : ~halts (TM_from_str "1RB0LD_0RC1RC_1RD1RG_1LA1RE_1LF0RC_---0LD_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13677_14 : ~halts (TM_from_str "1RB0LD_0RC1RC_1RD1RG_1LA1RE_1LF0RC_---0LD_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
