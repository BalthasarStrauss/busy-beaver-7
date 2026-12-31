(* SBC7_13836.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13836) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13836_00 : ~halts (TM_from_str "1RB0LE_0LC1RE_0LA1RD_0LB0RG_0RF1LC_1LC1RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13836_01 : ~halts (TM_from_str "1RB0LE_0LC1RE_0LA1RD_0LB0RG_0RF1LC_1LC1RA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13836_02 : ~halts (TM_from_str "1RB0LE_0LC1RE_1LA0RD_1RC1LB_1LF---_1LD0LG_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC1LE_1RA0LD_1LC1RB_1RF---_1RD0RG_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13836_03 : ~halts (TM_from_str "1RB0LE_0LC1RE_1RD0LC_1LA0RF_1RF1RB_0RB1LG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13836_04 : ~halts (TM_from_str "1RB0LE_0LC1RE_1RD1LB_0RA1LF_0RF0LC_1RC0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13836_05 : ~halts (TM_from_str "1RB0LE_0LC1RE_1RD1LB_0RA1LG_0RF0LC_1RC---_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13836_06 : ~halts (TM_from_str "1RB0LE_0LC1RF_---0LD_0LE0RF_1LA1RE_1RG1RC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13836_07 : ~halts (TM_from_str "1RB0LE_0LC1RF_---0RD_0LE1LB_1RF1LD_0RG0RC_1LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13836_08 : ~halts (TM_from_str "1RB0LE_0LC1RF_---1LD_0RA0RF_1LA1RE_1RD0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13836_09 : ~halts (TM_from_str "1RB0LE_0LC1RF_---1LD_0RA0RF_1LA1RE_1RD1RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13836_10 : ~halts (TM_from_str "1RB0LE_0LC1RF_---1LD_0RA0RG_1LA1RE_1LB1RD_1RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13836_11 : ~halts (TM_from_str "1RB0LE_0LC1RF_---1LD_0RA0RG_1LA1RE_1LB1RD_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13836_12 : ~halts (TM_from_str "1RB0LE_0LC1RF_---1RD_0LA0RF_1LA1RE_1RG0RC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13836_13 : ~halts (TM_from_str "1RB0LE_0LC1RF_0LD1LC_1RE1RF_1RB---_0RA0RG_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13836_14 : ~halts (TM_from_str "1RB0LE_0LC1RF_0LE0LD_0RB0RG_1LA1RE_1RD---_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
