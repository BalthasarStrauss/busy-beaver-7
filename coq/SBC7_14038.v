(* SBC7_14038.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14038) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14038_00 : ~halts (TM_from_str "1RB0LE_1LC1LD_1RA0RB_0LC0RD_0LC1LF_0LA1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RD_1LA0LB_0RC0LD_0RC1RF_0RA1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14038_01 : ~halts (TM_from_str "1RB0LE_1LC1LD_1RA0RB_0LC0RD_0LC1LF_0LA1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RD_1LA0LB_0RC0LD_0RC1RF_0RA1RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14038_02 : ~halts (TM_from_str "1RB0LE_1LC1LD_1RF1RD_---0LA_1LB1LC_0RE1RG_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RD_1LF1LD_---0RA_1RB1RC_0LE1LG_0RG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14038_03 : ~halts (TM_from_str "1RB0LE_1LC1LE_---0LD_1RA0LA_1RB0RF_0RG1RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14038_04 : ~halts (TM_from_str "1RB0LE_1LC1LE_---0LD_1RA0LG_1LC0RF_0RA1RD_1RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14038_05 : ~halts (TM_from_str "1RB0LE_1LC1LE_---0LD_1RA0LG_1LC0RF_0RA1RD_1RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14038_06 : ~halts (TM_from_str "1RB0LE_1LC1LE_---0LD_1RA1LF_0LD0RE_0LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RE_---0RD_1LA1RF_0RD0LE_0RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14038_07 : ~halts (TM_from_str "1RB0LE_1LC1LE_---0LD_1RA1LF_0LD0RE_0LA0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RE_---0RD_1LA1RF_0RD0LE_0RA0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14038_08 : ~halts (TM_from_str "1RB0LE_1LC1LE_---0LD_1RA1LF_0LD0RE_0LA1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RE_---0RD_1LA1RF_0RD0LE_0RA1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14038_09 : ~halts (TM_from_str "1RB0LE_1LC1LE_---0LD_1RA1LF_0LD0RE_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RE_---0RD_1LA1RF_0RD0LE_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14038_10 : ~halts (TM_from_str "1RB0LE_1LC1LE_---0LD_1RA1LF_0LD0RE_0LA1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RE_---0RD_1LA1RF_0RD0LE_0RA1RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14038_11 : ~halts (TM_from_str "1RB0LE_1LC1LE_---0LD_1RA1LG_0RA1RF_0RG0RD_0LE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G G D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14038_12 : ~halts (TM_from_str "1RB0LE_1LC1LE_---0RD_0RB1LE_0LF0RE_1RA1LG_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RE_---0LD_0LB1RE_0RF0LE_1LA1RG_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14038_13 : ~halts (TM_from_str "1RB0LE_1LC1LE_0LA0LD_1RA0LA_0RC0RF_0RG1RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14038_14 : ~halts (TM_from_str "1RB0LE_1LC1LE_0LA0LD_1RA0LF_0LD0RE_0RB0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RE_0RA0RD_1LA0RF_0RD0LE_0LB0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
