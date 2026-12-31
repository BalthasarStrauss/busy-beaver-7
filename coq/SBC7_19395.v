(* SBC7_19395.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19395) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19395_00 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0RA_1LA0LG_0RF0RE_1LB1RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0LA_1RA0RG_0LF0LE_1RB1LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19395_01 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0RA_1LA0LG_0RF0RE_1LG1RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD0LA_1RA0RG_0LF0LE_1RG1LE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19395_02 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0RB_1RE0LE_0RF0RG_1LC1RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19395_03 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD0RB_1RE0LE_0RF1RG_1LC1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19395_04 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1LG_1LA1RF_1RD0RE_0RC0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0001 d1a=01 *)
Lemma sbc7_19395_05 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1RF_1RD1LB_1RC1RF_0RB0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [0;1] [1] [1;0;0;1] [0;0;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19395_06 : ~halts (TM_from_str "1RB1LC_0LA0RE_1LD0LA_0LE0LG_0RF0LD_1LA1RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_1RD0RA_0RE0RG_0LF0RD_1RA1LF_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C A [1] [1] [0] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19395_07 : ~halts (TM_from_str "1RB1LC_0LA0RE_1LD0LA_0LE1LG_0RF0LD_1LA1RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LE_1RD0RA_0RE1RG_0LF0RD_1RA1LF_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C A [1] [1] [0] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19395_08 : ~halts (TM_from_str "1RB1LC_0LA0RE_1RA0LD_1LA1RF_1RD0RE_0RC0RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19395_09 : ~halts (TM_from_str "1RB1LC_0LA0RF_0LD0LA_0LE---_1LA0LF_0RF1RG_1RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LF_0RD0RA_0RE---_1RA0RF_0LF1LG_1LE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_19395_10 : ~halts (TM_from_str "1RB1LC_0LA0RF_1LD0RD_0LE0RG_1RA0RB_---1RE_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_19395_11 : ~halts (TM_from_str "1RB1LC_0LA0RF_1LD0RD_0LE0RG_1RA1RB_---1RE_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19395_12 : ~halts (TM_from_str "1RB1LC_0LA0RF_1LD1RE_0LE0RB_1RF0LF_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19395_13 : ~halts (TM_from_str "1RB1LC_0LA0RG_0LD---_1LE1RF_0LF0RB_1RG0LG_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19395_14 : ~halts (TM_from_str "1RB1LC_0LA0RG_0LD0LA_1LE0RE_1LF1RG_1LA1RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA0LG_0RD0RA_1RE0LE_1RF1LG_1RA1LF_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
