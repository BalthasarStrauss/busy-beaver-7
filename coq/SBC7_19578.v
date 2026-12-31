(* SBC7_19578.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19578) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19578_00 : ~halts (TM_from_str "1RB1LD_0RC1LE_1LD1RE_1RB0LG_0RF0LA_1RC0RB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19578_01 : ~halts (TM_from_str "1RB1LD_0RC1LE_1LD1RF_0RB0RF_0LA0RB_0RE0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19578_02 : ~halts (TM_from_str "1RB1LD_0RC1LE_1LD1RF_1RB0RF_0LA0RB_0RE0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19578_03 : ~halts (TM_from_str "1RB1LD_0RC1LE_1RD0LB_1LB1RB_0LA1LF_0LC0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_1LD0RB_1RB1LB_0RA1RF_0RC0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E F [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19578_04 : ~halts (TM_from_str "1RB1LD_0RC1LE_1RD1RA_0LA1RF_0RC0RE_0RG0LA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_19578_05 : ~halts (TM_from_str "1RB1LD_0RC1LE_1RD1RF_1LB1LE_0LA0LG_1LA0RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_1LD1LF_1RB1RE_0RA0RG_1RA0LC_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19578_06 : ~halts (TM_from_str "1RB1LD_0RC1LE_1RD1RF_1LB1LE_0LA0LG_1LA0RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_1LD1LF_1RB1RE_0RA0RG_1RA0LC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19578_07 : ~halts (TM_from_str "1RB1LD_0RC1LE_1RD1RF_1LB1LG_0LA0LE_---0RE_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_1LD1LF_1RB1RG_0RA0RE_---0LE_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19578_08 : ~halts (TM_from_str "1RB1LD_0RC1LE_1RD1RF_1LB1LG_0LA0LE_---0RE_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_1LD1LF_1RB1RG_0RA0RE_---0LE_1LB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19578_09 : ~halts (TM_from_str "1RB1LD_0RC1LF_0RD0RE_1LB1LG_1LF0LA_1LD---_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_0LD0LE_1RB1RG_1RF0RA_1RD---_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_19578_10 : ~halts (TM_from_str "1RB1LD_0RC1LF_0RD0RE_1LB1LG_1LF0LA_1LD---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_0LD0LE_1RB1RG_1RF0RA_1RD---_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_19578_11 : ~halts (TM_from_str "1RB1LD_0RC1LF_0RD0RE_1LB1LG_1LF0LA_1LD---_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_0LD0LE_1RB1RG_1RF0RA_1RD---_1LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=010110 d1=110110 d1a=11 *)
Lemma sbc7_19578_12 : ~halts (TM_from_str "1RB1LD_0RC1LF_0RD0RG_1LE1LA_0LB---_0LG1LG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RF_0LD0LG_1RE1RA_0RB---_0RG1RG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A B [0] [0] [1;0;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19578_13 : ~halts (TM_from_str "1RB1LD_0RC1LF_1LD1RE_0LA0RE_0RF0RG_0LA0RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19578_14 : ~halts (TM_from_str "1RB1LD_0RC1LF_1LD1RE_0LA0RG_1RB1RD_0RC0RF_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
