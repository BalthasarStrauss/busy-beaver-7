(* SBC7_20304.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20304) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20304_00 : ~halts (TM_from_str "1RB1RF_1LB0LC_1RD0LF_0RE0RG_0LA1RC_1RB0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20304_01 : ~halts (TM_from_str "1RB1RF_1LB0LC_1RD0LF_0RE0RG_0LF1RC_1RB0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20304_02 : ~halts (TM_from_str "1RB1RF_1LB0RC_0LD1LA_0LE1LD_1RE1RC_0RA0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20304_03 : ~halts (TM_from_str "1RB1RF_1LB0RC_1RE1LD_0LC1LD_1RA1RA_0RE0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_20304_04 : ~halts (TM_from_str "1RB1RF_1LB1LC_0LD0RA_0LE1LG_1RF1LC_0RA0LB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RB1RC_0RD0LA_0RE1RG_1LF1RC_0LA0RB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_20304_05 : ~halts (TM_from_str "1RB1RF_1LB1LC_0LD0RA_0LE1LG_1RF1LC_0RA0LE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RB1RC_0RD0LA_0RE1RG_1LF1RC_0LA0RE_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20304_06 : ~halts (TM_from_str "1RB1RF_1LB1LC_0LD0RA_1LE0LG_1RC1LC_1LD0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RB1RC_0RD0LA_1RE0RG_1LC1RC_1RD0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20304_07 : ~halts (TM_from_str "1RB1RF_1LB1LC_0LD1LG_1LE1LD_1RA1LC_1LD0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RB1RC_0RD1RG_1RE1RD_1LA1RC_1RD0LA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20304_08 : ~halts (TM_from_str "1RB1RF_1LB1LC_1LD0LG_1LE1LA_1RD0RA_1LC0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RB1RC_1RD0RG_1RE1RA_1LD0LA_1RC0LE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_20304_09 : ~halts (TM_from_str "1RB1RF_1LB1RC_---0LD_1LA0LE_1LD1RD_1RE0RG_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E E F [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20304_10 : ~halts (TM_from_str "1RB1RF_1LB1RC_1LE0LD_0LD1LC_1RA0RD_0RG0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20304_11 : ~halts (TM_from_str "1RB1RF_1LB1RC_1LE0LD_1RG1LC_1RA0RD_0RE0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20304_12 : ~halts (TM_from_str "1RB1RF_1LB1RC_1RA0RD_0LD1LE_1LC0LD_0RG0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20304_13 : ~halts (TM_from_str "1RB1RF_1LB1RC_1RE0RD_1RE---_1LF1RF_0RC0LG_1LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_20304_14 : ~halts (TM_from_str "1RB1RF_1LB1RC_1RE1LD_0LF0LC_0RB1LA_---0LG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RB1LC_1LE1RD_0RF0RC_0LB1RA_---0RG_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B F [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [0;1;0;1] 15000%N. Qed.
