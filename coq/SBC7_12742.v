(* SBC7_12742.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12742) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12742_00 : ~halts (TM_from_str "1RB---_1RC1RG_0RD0RB_1RE0LF_0LD1RB_1LD1RF_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=111 d1=101 d1a=- *)
Lemma sbc7_12742_01 : ~halts (TM_from_str "1RB---_1RC1RG_0RD1RA_1RE0LF_1LD0RA_1LB0LE_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C B [0] [1] [0] [1] [1;1;1] [1;0;1] [1;0;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12742_02 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_1LE0LC_0LF1LE_1RA---_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_12742_03 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RF_1RC0LE_1LC0LD_1LG0RB_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LF_1LC0RE_1RC0RD_1RG0LB_0RG1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12742_04 : ~halts (TM_from_str "1RB0LA_0LB0RC_1LD1RF_1LE0RG_1RB1RA_0RD1RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12742_05 : ~halts (TM_from_str "1RB0LA_0LB1LC_1RD0LA_1RE0RD_1LC0RF_1RG---_1RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12742_06 : ~halts (TM_from_str "1RB0LA_0LB1LC_1RD0RF_1LA0RE_1RC1RG_0RD0LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12742_07 : ~halts (TM_from_str "1RB0LA_0LB1LC_1RD0RF_1LA0RE_1RC1RG_0RD0LC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12742_08 : ~halts (TM_from_str "1RB0LA_0LC---_1RD0LC_1RE1RF_0LF1LG_0RG1LC_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12742_09 : ~halts (TM_from_str "1RB0LA_0LC0RA_1RD1LB_0RE---_1LG1RF_0RG1LB_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=011110 d1a=- *)
Lemma sbc7_12742_10 : ~halts (TM_from_str "1RB0LA_0LC0RD_0LD1LB_0RE0LG_1RF---_1RG0RE_1LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [0;1;1;1;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12742_11 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RD1LA_1RE1RA_1LA0RF_0RB1RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12742_12 : ~halts (TM_from_str "1RB0LA_0LC0RE_1RE1LD_0LC0RA_0RF---_1LD1RG_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12742_13 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RF0LD_0RE1RE_1LA0RG_1RE---_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12742_14 : ~halts (TM_from_str "1RB0LA_0LC0RG_1RG1RD_1LE1RF_0RF0LF_0RB0LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
