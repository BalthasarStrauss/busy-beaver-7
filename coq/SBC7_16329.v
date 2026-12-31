(* SBC7_16329.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16329) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16329_00 : ~halts (TM_from_str "1RB1LE_1RC1LD_1LB0RG_0LA1RA_1RF1LE_---0RB_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16329_01 : ~halts (TM_from_str "1RB1LE_1RC1LD_1LB0RG_0LA1RD_1RF1LE_---0RB_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16329_02 : ~halts (TM_from_str "1RB1LE_1RC1LD_1LB0RG_0LA1RE_1RF1LE_---0RB_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16329_03 : ~halts (TM_from_str "1RB1LE_1RC1LD_1LD0RE_0RG0RA_1RF---_1LB0RG_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16329_04 : ~halts (TM_from_str "1RB1LE_1RC1LD_1RD0RF_0LA0RB_1RD1LE_0RD1RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16329_05 : ~halts (TM_from_str "1RB1LE_1RC1LD_1RD0RG_0LA---_1RF1LE_0LA0RB_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16329_06 : ~halts (TM_from_str "1RB1LE_1RC1LD_1RD0RG_0LA---_1RF1LE_0LA0RB_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16329_07 : ~halts (TM_from_str "1RB1LE_1RC1LD_1RD0RG_0LA0RF_1RF1LE_---0RB_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010001 d1=011001 d1a=011 *)
Lemma sbc7_16329_08 : ~halts (TM_from_str "1RB1LE_1RC1LE_0RD0RE_1LA0RG_1LF1RC_0LA0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [1] [1] [0;1;1] [1] [0;1;0;0;0;1] [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010001 d1=011001 d1a=011 *)
Lemma sbc7_16329_09 : ~halts (TM_from_str "1RB1LE_1RC1LE_0RD0RE_1LB0RG_1LF1RC_0LA0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [1] [1] [0;1;1] [1] [0;1;0;0;0;1] [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16329_10 : ~halts (TM_from_str "1RB1LE_1RC1LE_1LD0LG_---0LB_1LF1RC_0LA0RC_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RE_1RD0RG_---0RB_1RF1LC_0RA0LC_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16329_11 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD---_1LE1RG_0LB0RC_0LB1RG_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16329_12 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD---_1LE1RG_0LB0RC_0RA1LC_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16329_13 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD---_1LE1RG_0LB0RC_0RA1RG_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16329_14 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD0LE_1LE0RE_0LB1LC_0LC1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RF_0LD0RE_1RE0LE_0RB1RC_0RC1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
