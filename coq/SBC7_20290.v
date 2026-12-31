(* SBC7_20290.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20290) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20290_00 : ~halts (TM_from_str "1RB1RF_0LC1RC_0LC1LD_1LE0LG_1RA0RC_0RE0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20290_01 : ~halts (TM_from_str "1RB1RF_0LC1RC_0RF1LD_0LE0LG_1LA0LB_1LB1RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LC_0LF1RD_0RE0RG_1RA0RB_1RB1LC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20290_02 : ~halts (TM_from_str "1RB1RF_0LC1RC_0RG1RD_1LE---_1RA0LF_0LG1LE_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B G [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20290_03 : ~halts (TM_from_str "1RB1RF_0LC1RC_0RG1RD_1LE---_1RA0LF_0LG1LE_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B G [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20290_04 : ~halts (TM_from_str "1RB1RF_0LC1RC_1RE0RD_1RE---_1LF1RF_0RC0LG_1LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20290_05 : ~halts (TM_from_str "1RB1RF_0LC1RD_0RD1LA_1RE0RB_1LF1RC_---0LG_1LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20290_06 : ~halts (TM_from_str "1RB1RF_0LC1RD_1LA1LC_1LF1RE_0RA0RG_0RA0LC_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20290_07 : ~halts (TM_from_str "1RB1RF_0LC1RD_1RC1RD_1LE0RA_---0LB_1RG0LD_0LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D F [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20290_08 : ~halts (TM_from_str "1RB1RF_0LC1RD_1RC1RD_1LE0RA_---0LB_1RG0LD_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D F [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20290_09 : ~halts (TM_from_str "1RB1RF_0LC1RD_1RE0RD_1RE---_1LF1RF_0RC0LG_1LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20290_10 : ~halts (TM_from_str "1RB1RF_0LC1RD_1RE1LD_1LC0LD_---0RA_0RG0LA_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_20290_11 : ~halts (TM_from_str "1RB1RF_0LC1RE_0LA0LD_1RE0RE_1LB1RA_0RE0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_20290_12 : ~halts (TM_from_str "1RB1RF_0LC1RE_0LA0LD_1RE0RE_1LB1RA_0RE0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_20290_13 : ~halts (TM_from_str "1RB1RF_0LC1RE_0LA0LD_1RE0RE_1LB1RA_0RE0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20290_14 : ~halts (TM_from_str "1RB1RF_0LC1RE_0RG1RD_0LB---_0RF0LF_1LG1RC_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
