(* SBC7_13368.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13368) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13368_00 : ~halts (TM_from_str "1RB0LC_0LA0LG_1RD1LB_0RE0LC_0RF0RD_1LG1RC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13368_01 : ~halts (TM_from_str "1RB0LC_0LA0LG_1RD1LB_0RE0LD_0RF0RD_1LB1RC_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13368_02 : ~halts (TM_from_str "1RB0LC_0LA0LG_1RD1LB_0RE1RB_0RF0RD_1RA1RC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13368_03 : ~halts (TM_from_str "1RB0LC_0LA0RC_0RD0RG_1LE1RF_0LF0RB_1RC0RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13368_04 : ~halts (TM_from_str "1RB0LC_0LA0RC_0RD0RG_1LE1RF_0LF0RB_1RC1RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13368_05 : ~halts (TM_from_str "1RB0LC_0LA0RC_0RD0RG_1LE1RF_0LF1LD_1RC0RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13368_06 : ~halts (TM_from_str "1RB0LC_0LA0RC_0RD1LE_1LE1RF_0LF0RB_1RC0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13368_07 : ~halts (TM_from_str "1RB0LC_0LA0RC_0RD1LE_1LE1RF_0LF0RB_1RC1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_13368_08 : ~halts (TM_from_str "1RB0LC_0LA0RC_0RD1LG_1LE---_1RF0RF_1RA1RE_1LB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E F [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13368_09 : ~halts (TM_from_str "1RB0LC_0LA0RC_0RD1LG_1RE0RA_1RF---_1RA1LF_1RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13368_10 : ~halts (TM_from_str "1RB0LC_0LA0RC_0RD1RE_1LE1RF_0LF---_1RG0RB_0RD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13368_11 : ~halts (TM_from_str "1RB0LC_0LA0RC_0RD1RE_1LE1RF_0LF---_1RG0RB_0RD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13368_12 : ~halts (TM_from_str "1RB0LC_0LA0RC_1LD0RE_1LA0LB_1RF0RG_1LA0RE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA0LC_1RD0LE_1RA0RB_1LF0LG_1RA0LE_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13368_13 : ~halts (TM_from_str "1RB0LC_0LA0RC_1LD1RE_0LE---_0RF0LG_1LA0RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13368_14 : ~halts (TM_from_str "1RB0LC_0LA0RC_1LD1RE_0LE0RA_0RF1LD_1LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
