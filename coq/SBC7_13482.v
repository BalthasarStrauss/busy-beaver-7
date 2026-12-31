(* SBC7_13482.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13482) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13482_00 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD0RF_1LE0LB_0RC---_1LB1LE_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD0LF_1RE0RB_0LC---_1RB1RE_0RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13482_01 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD0RF_1LE0LB_0RF---_1LB0RF_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD0LF_1RE0RB_0LF---_1RB0LF_0RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13482_02 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD1LB_1LE0LF_0RF---_0LA1LA_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD1RB_1RE0RF_0LF---_0RA1RA_1LB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=- *)
Lemma sbc7_13482_03 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD1RD_0RE0LB_0RB1LF_0LD---_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_13482_04 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD1RF_1RE1LA_1RC0RE_0RA0RD_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13482_05 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD1RF_1RE1LA_1RC0RE_0RA0RD_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13482_06 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD---_1LE0LE_0LB1LF_0LB0LD_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD---_1RE0RE_0RB1RF_0RB0RD_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13482_07 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD---_1LE0LE_0LB1LF_0LB0LD_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD---_1RE0RE_0RB1RF_0RB0RD_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13482_08 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD---_1LE0LE_0RA1LF_0LB0LD_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD---_1RE0RE_0LA1RF_0RB0RD_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13482_09 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD---_1LE0LE_0RA1LF_0LB0LD_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD---_1RE0RE_0LA1RF_0RB0RD_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13482_10 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD---_1LE0LE_0RB1LF_0LB0LD_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD---_1RE0RE_0LB1RF_0RB0RD_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13482_11 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD---_1LE0LE_0RB1LF_0LB0LD_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD---_1RE0RE_0LB1RF_0RB0RD_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13482_12 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD---_1LE0LE_0RE1LF_0LB0LD_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD---_1RE0RE_0LE1RF_0RB0RD_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13482_13 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD---_1LE0LE_0RE1LF_0LB0LD_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD---_1RE0RE_0LE1RF_0RB0RD_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13482_14 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD---_1LE0LE_0RG1LF_0LB0LD_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD---_1RE0RE_0LG1RF_0RB0RD_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
