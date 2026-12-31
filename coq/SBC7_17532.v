(* SBC7_17532.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17532) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17532_00 : ~halts (TM_from_str "1RB0LD_0RC1LC_1LD1RE_1LB1LF_1RB0RC_1LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RC_1RD1LE_1RB1RF_1LB0LC_1RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [1] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17532_01 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD0LE_0LE0RF_0RA1LF_0LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD0RE_0RE0LF_0LA1RF_0RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17532_02 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD0LE_0LE1RB_0RG1LF_0LA0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD0RE_0RE1LB_0LG1RF_0RA0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17532_03 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD0RF_0LE1RG_1LB1LC_0LA1RB_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD0LF_0RE1LG_1RB1RC_0RA1LB_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17532_04 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD1RB_0LE0RF_1LG1LF_0LA0RC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD1LB_0RE0LF_1RG1RF_0RA0LC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17532_05 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD1RB_0LE0RF_1RA1LF_0LA1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD1LB_0RE0LF_1LA1RF_0RA1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17532_06 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD1RB_0LE1RB_0RG1LF_0LA1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD1LB_0RE1LB_0LG1RF_0RA1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17532_07 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD1RB_0LE1RB_1LG1LF_0LA0RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD1LB_0RE1LB_1RG1RF_0RA0LF_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17532_08 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD1RG_1LE0LB_1RG1LF_0LD0RC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD1LG_1RE0RB_1LG1RF_0RD0LC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17532_09 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RF_0LE1LD_1RG1LF_0LA1LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LF_0RE1RD_1LG1RF_0RA1RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17532_10 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RF_1LE1LF_1RC1RA_0LA1LB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LF_1RE1RF_1LC1LA_0RA1RB_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=100111 d1=110111 d1a=11 *)
Lemma sbc7_17532_11 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RG_1LE1RA_1RB1LF_1LB---_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LG_1RE1LA_1LB1RF_1RB---_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G F D [0] [1] [0;1] [1] [1;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;1;0;1] [1;1] [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=001111 d1=101111 d1a=1 *)
Lemma sbc7_17532_12 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RG_1LE1RC_0RB1LF_1LB---_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LG_1RE1LC_0LB1RF_1RB---_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E A [0] [1] [1;0] [1] [0;0;1;1;1;1] [1;0;1;1;1;1] [1;0;1;0;1;0] [1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=001111 d1=101111 d1a=1 *)
Lemma sbc7_17532_13 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RG_1LE1RG_0LA1LF_1LB---_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LG_1RE1LG_0RA1RF_1RB---_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E A [0] [1] [1;0] [1] [0;0;1;1;1;1] [1;0;1;1;1;1] [1;0;1;0;1;0] [1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17532_14 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD0LE_0LE1RB_0RA1LF_0LA0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD0RE_0RE1LB_0LA1RF_0RA0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
