(* SBC7_19895.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19895) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19895_00 : ~halts (TM_from_str "1RB1LF_1LC0RG_0RA0LD_1LE---_1RE1LA_0LC0LB_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_0LA0RD_1RE---_1LE1RA_0RC0RB_0LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_19895_01 : ~halts (TM_from_str "1RB1LF_1LC0RG_0RA0LD_1LE1LB_1LF1LB_1RB---_0LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_0LA0RD_1RE1RB_1RF1RB_1LB---_0RG1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D B [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19895_02 : ~halts (TM_from_str "1RB1LF_1LC0RG_0RA1LD_1LE1LB_1LF0RF_1RB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_0LA1RD_1RE1RB_1RF0LF_1LB0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19895_03 : ~halts (TM_from_str "1RB1LF_1LC0RG_0RB0LD_1RE---_1LA0LA_0LB0LE_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_0LB0RD_1LE---_1RA0RA_0RB0RE_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19895_04 : ~halts (TM_from_str "1RB1LF_1LC0RG_0RB0LD_1RE---_1LA0LA_0LB0LE_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_0LB0RD_1LE---_1RA0RA_0RB0RE_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19895_05 : ~halts (TM_from_str "1RB1LF_1LC0RG_0RD1LB_1LE0LC_1LF0RF_1RB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_0LD1RB_1RE0RC_1RF0LF_1LB0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19895_06 : ~halts (TM_from_str "1RB1LF_1LC0RG_0RD1LB_1LE0LC_1LF1RF_1RB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_0LD1RB_1RE0RC_1RF1LF_1LB0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19895_07 : ~halts (TM_from_str "1RB1LF_1LC0RG_0RD1LD_1LE0LC_1LF1RF_1RB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_0LD1RD_1RE0RC_1RF1LF_1LB0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_19895_08 : ~halts (TM_from_str "1RB1LF_1LC0RG_0RG1LD_1LE1LF_0RA0LC_1RB---_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_0LG1RD_1RE1RF_0LA0RC_1LB---_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19895_09 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LA1LD_1LE1LC_1LF0RF_1RB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_1RA1RD_1RE1RC_1RF0LF_1LB0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19895_10 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LA1LD_1RC0LE_1RC---_1RB0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_1RA1RD_1LC0RE_1LC---_1LB0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [0] [0;1] [0] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19895_11 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LA1LD_1RC1LE_1LF---_1RB0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_1RA1RD_1LC1RE_1RF---_1LB0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19895_12 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LD0LC_1RE0RA_0RF0RB_0LB---_1RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_1RD0RC_1LE0LA_0LF0LB_0RB---_1LE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19895_13 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LF1LD_0LE---_0RB1LC_1RB0LG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_1RF1RD_0RE---_0LB1RC_1LB0RG_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19895_14 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LF1LD_0LE0RF_0RB1LC_1RB0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_1RF1RD_0RE0LF_0LB1RC_1LB0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.
