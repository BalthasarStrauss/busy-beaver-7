(* SBC7_16395.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16395) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16395_00 : ~halts (TM_from_str "1RB1LF_0RC1LA_1LB0RD_1RE0RG_1LB---_1LG1LG_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RA_1RB0LD_1LE0LG_1RB---_1RG1RG_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16395_01 : ~halts (TM_from_str "1RB1LF_0RC1LA_1LB0RD_1RE0RG_1LB---_1RA1LG_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RA_1RB0LD_1LE0LG_1RB---_1LA1RG_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16395_02 : ~halts (TM_from_str "1RB1LF_0RC1LA_1LD1RE_0LE0RG_1RB0LF_0RC1RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_16395_03 : ~halts (TM_from_str "1RB1LF_0RC1LB_0LD0RA_0RE0LA_1LF0LC_1LG---_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RB_0RD0LA_0LE0RA_1RF0RC_1RG---_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F C [0] [1] [0;1;1] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_16395_04 : ~halts (TM_from_str "1RB1LF_0RC1LB_0RD0LA_1RE1LB_1LA0LG_0LD0LE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RB_0LD0RA_1LE1RB_1RA0RG_0RD0RE_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_16395_05 : ~halts (TM_from_str "1RB1LF_0RC1LC_0LD0RA_0RE0LA_1LF0LC_1LG---_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RC_0RD0LA_0LE0RA_1RF0RC_1RG---_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F C [0] [1] [0;1;1] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_16395_06 : ~halts (TM_from_str "1RB1LF_0RC1LC_0RD0LA_1RE1LB_1LA0LG_0LD0LE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RC_0LD0RA_1LE1RB_1RA0RG_0RD0RE_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16395_07 : ~halts (TM_from_str "1RB1LF_0RC1LC_0RD0LE_0LE0RF_1RF1LA_0RG---_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16395_08 : ~halts (TM_from_str "1RB1LF_0RC1LC_0RD0LE_1LB0RF_1RF1LA_0RG---_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16395_09 : ~halts (TM_from_str "1RB1LF_0RC1LC_1LA0RD_1LE1RE_0LA0RG_0LE0LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RC_1RA0LD_1RE1LE_0RA0LG_0RE0RE_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16395_10 : ~halts (TM_from_str "1RB1LF_0RC1LC_1LA0RD_1LE1RE_0LA0RG_0LE0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RC_1RA0LD_1RE1LE_0RA0LG_0RE0LA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16395_11 : ~halts (TM_from_str "1RB1LF_0RC1LC_1LA0RD_1LE1RE_0LA0RG_0LE0RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RC_1RA0LD_1RE1LE_0RA0LG_0RE0LB_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16395_12 : ~halts (TM_from_str "1RB1LF_0RC1LC_1LA0RD_1LE1RE_0LA0RG_0LE0RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RC_1RA0LD_1RE1LE_0RA0LG_0RE0LD_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16395_13 : ~halts (TM_from_str "1RB1LF_0RC1LC_1LA0RD_1LE1RE_0LA0RG_0LE1RE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RC_1RA0LD_1RE1LE_0RA0LG_0RE1LE_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16395_14 : ~halts (TM_from_str "1RB1LF_0RC1LC_1LD0RD_0LE0RF_1LA1LC_0LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1RC_1RD0LD_0RE0LF_1RA1RC_0RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
