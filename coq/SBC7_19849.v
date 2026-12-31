(* SBC7_19849.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19849) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19849_00 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LG0LD_1RE0LA_0RF0RC_0RB0RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19849_01 : ~halts (TM_from_str "1RB1LF_0LC1RD_1RB1LA_1RE---_1RC1RG_1RE0LA_0RG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19849_02 : ~halts (TM_from_str "1RB1LF_0LC1RD_1RB1LA_1RE0LC_1RC1RG_---0LA_0RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19849_03 : ~halts (TM_from_str "1RB1LF_0LC1RE_0RA0LD_1LA0RG_1RD---_0RC1LF_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_19849_04 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LA1LD_0LC1RA_0RD0RG_1RC0RB_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19849_05 : ~halts (TM_from_str "1RB1LF_0LC1RE_1RE1LD_0LE1RA_0RF0LG_1LB0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LE_1LE1RD_0RE1LA_0LF0RG_1RB0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19849_06 : ~halts (TM_from_str "1RB1LF_0LC1RE_1RE1LD_1LB0LF_0RD0LA_0RG---_0RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LE_1LE1RD_1RB0RF_0LD0RA_0LG---_0LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_19849_07 : ~halts (TM_from_str "1RB1LF_0LC1RE_1RE1LD_1LE0LF_1LC1RA_---0RG_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LE_1LE1RD_1RE0RF_1RC1LA_---0LG_0RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19849_08 : ~halts (TM_from_str "1RB1LF_0LC1RF_1LD0LD_1RE0LD_0RB1LA_0RG---_1LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19849_09 : ~halts (TM_from_str "1RB1LF_0LC1RF_1LD1RC_1RE0LD_0RB1LA_0RG---_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19849_10 : ~halts (TM_from_str "1RB1LF_0LC1RF_1RA1LD_1RE0LG_1RB1LE_1RD0RB_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_19849_11 : ~halts (TM_from_str "1RB1LF_0LC1RG_0LA0LD_1RE---_0RB0LE_1LE0LD_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LG_0RA0RD_1LE---_0LB0RE_1RE0RD_0LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_19849_12 : ~halts (TM_from_str "1RB1LF_0LC1RG_0LA0LD_1RE---_0RB0LE_1LE0LD_0RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LG_0RA0RD_1LE---_0LB0RE_1RE0RD_0LD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_19849_13 : ~halts (TM_from_str "1RB1LF_0LC1RG_0LA0LD_1RE---_0RB0LE_1LE0LD_0RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LG_0RA0RD_1LE---_0LB0RE_1RE0RD_0LD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19849_14 : ~halts (TM_from_str "1RB1LF_0LC1RG_1LA1RD_0RE0LA_1LC0RA_1LG---_0LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LG_1RA1LD_0LE0RA_1RC0LA_1RG---_0RE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F E [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
