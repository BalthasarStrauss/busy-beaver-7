(* SBC7_19515.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19515) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19515_00 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RG_0RF---_1RA0RG_0LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LG_0LF---_1LA0LG_0RF1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19515_01 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RG_0RF---_1RA0RG_0LG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LG_0LF---_1LA0LG_0RG1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19515_02 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE0RG_0RF---_1RA0RG_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE0LG_0LF---_1LA0LG_1RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19515_03 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE1LE_0RF---_0RB0RG_0LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE1RE_0LF---_0LB0LG_0RF1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19515_04 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE1LE_0RF---_0RB0RG_0LG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE1RE_0LF---_0LB0LG_0RG1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19515_05 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE1LE_0RF---_0RB0RG_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE1RE_0LF---_0LB0LG_1RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19515_06 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE1LE_0RF---_0RG0RG_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE1RE_0LF---_0LG0LG_1RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19515_07 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE1LE_0RF---_1LG0RG_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE1RE_0LF---_1RG0LG_1RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19515_08 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE1LE_0RF---_1RA0RG_0LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE1RE_0LF---_1LA0LG_0RF1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19515_09 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE1LE_0RF---_1RA0RG_0LG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE1RE_0LF---_1LA0LG_0RG1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19515_10 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1LE1LE_0RF---_1RA0RG_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_1RE1RE_0LF---_1LA0LG_1RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_19515_11 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LB0LG_1LE1RF_---0RF_1LG1RB_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LD_0RB0RG_1RE1LF_---0LF_1RG1LB_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G C [1] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19515_12 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LD1LG_1LE0LB_1LB0RF_0RD0RC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LD_0RD1RG_1RE0RB_1RB0LF_0LD0LC_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_19515_13 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_---0RE_1LA0RF_1RA0RG_0RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_---0LE_1RA0LF_1LA0LG_0LF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [0;1;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_19515_14 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_---1RE_1RD0LF_1RA0RG_0RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_---1LE_1LD0RF_1LA0LG_0LF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [0;1;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1;1;1] [0;1;1;1] 15000%N. Qed.
