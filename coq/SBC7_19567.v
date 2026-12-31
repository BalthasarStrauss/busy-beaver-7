(* SBC7_19567.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19567) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19567_00 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1LC_1LE0RG_0LF---_0LA0LE_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1RC_1RE0LG_0RF---_0RA0RE_1RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19567_01 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD1LF_1RE0LA_1LA1RE_0LB---_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD1RF_1LE0RA_1RA1LE_0RB---_1RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19567_02 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LD1RA_0RE1RF_0RB1LF_0LA0LE_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19567_03 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LD1RE_0LA1LA_0RF0LA_1RC0RB_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=11 *)
Lemma sbc7_19567_04 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LD1RE_1RC1LF_0RD0RG_1RB1LA_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1] [1] [0;1;1] [1;1;1] [1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19567_05 : ~halts (TM_from_str "1RB1LD_0RC0LG_1LD1RG_0LE---_0RA1LF_1LB0LA_0RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_1RD1LG_0RE---_0LA1RF_1RB0RA_0LC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19567_06 : ~halts (TM_from_str "1RB1LD_0RC0LG_1RD1LA_1LE0RA_0LB1LF_0LA---_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_1LD1RA_1RE0LA_0RB1RF_0RA---_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A B [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19567_07 : ~halts (TM_from_str "1RB1LD_0RC0LG_1RD1LA_1LE1LE_0LB1LF_0LA---_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_1LD1RA_1RE1RE_0RB1RF_0RA---_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A B [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19567_08 : ~halts (TM_from_str "1RB1LD_0RC0LG_1RD1RB_1LE0RA_0LB1LF_0LA---_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_1LD1LB_1RE0LA_0RB1RF_0RA---_0RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A B [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19567_09 : ~halts (TM_from_str "1RB1LD_0RC0LG_1RD1RE_1LE0RA_0LB1LF_0LA0RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_1LD1LE_1RE0LA_0RB1RF_0RA0LF_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A B [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19567_10 : ~halts (TM_from_str "1RB1LD_0RC0RA_0LD---_0RE0LB_1LF1RG_1LA0RD_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A F E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19567_11 : ~halts (TM_from_str "1RB1LD_0RC0RA_0LD---_0RE1LF_1RC1RG_1LA0RD_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A F E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19567_12 : ~halts (TM_from_str "1RB1LD_0RC0RA_0LD---_0RE1LF_1RF1RG_1LA0RD_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A F E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=101 d1a=- *)
Lemma sbc7_19567_13 : ~halts (TM_from_str "1RB1LD_0RC0RA_1LD1RD_0RE1LG_---1RF_1LC0RB_1LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [1] [0] [1] [0] [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19567_14 : ~halts (TM_from_str "1RB1LD_0RC0RA_1RD0LF_0RE1RA_0LF1RG_1LC1RF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
