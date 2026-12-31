(* SBC7_9665.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9665) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_9665_00 : ~halts (TM_from_str "1RB1LF_0LC---_0RD1RC_0RE0RC_1LF1RA_0LG1RG_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A A C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_9665_01 : ~halts (TM_from_str "1RB1LF_0LC---_0RD1RC_0RE0RC_1LF1RA_0LG1RG_1RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9665_02 : ~halts (TM_from_str "1RB1LF_0LC---_0RD1RC_1LE0RC_1LA0LA_0LG0LE_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0LD1LC_1RE0LC_1RA0RA_0RG0RE_1LD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9665_03 : ~halts (TM_from_str "1RB1LF_0LC---_0RD1RC_1LE0RC_1LA0LA_0LG0LE_1RD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0LD1LC_1RE0LC_1RA0RA_0RG0RE_1LD1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_9665_04 : ~halts (TM_from_str "1RB1LF_0LC---_0RD1RC_1LE0RC_1LA0LA_0LG0LE_1RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0LD1LC_1RE0LC_1RA0RA_0RG0RE_1LF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9665_05 : ~halts (TM_from_str "1RB1LF_0LC---_0RD1RC_1LE0RC_1LA0LA_1LG0LE_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0LD1LC_1RE0LC_1RA0RA_1RG0RE_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9665_06 : ~halts (TM_from_str "1RB1LF_0LC---_0RD1RC_1LE0RE_0LA0RC_0LG---_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0LD1LC_1RE0LE_0RA0LC_0RG---_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9665_07 : ~halts (TM_from_str "1RB1LF_0LC---_0RD1RC_1LE0RE_0LA1RB_0LG1LE_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0LD1LC_1RE0LE_0RA1LB_0RG1RE_0LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9665_08 : ~halts (TM_from_str "1RB1LF_0LC---_0RD1RC_1LE0RE_0LA1RB_0LG1LE_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0LD1LC_1RE0LE_0RA1LB_0RG1RE_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9665_09 : ~halts (TM_from_str "1RB1LF_0LC---_0RD1RC_1LE1RC_1LA1LF_0LA0LG_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0LD1LC_1RE1LC_1RA1RF_0RA0RG_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9665_10 : ~halts (TM_from_str "1RB1LF_0LC---_0RD1RC_1LE1RC_1LA1LF_0LA0LG_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0LD1LC_1RE1LC_1RA1RF_0RA0RG_1LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9665_11 : ~halts (TM_from_str "1RB1LF_0LC---_0RD1RC_1LE1RC_1LA1RF_0LA0LG_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0LD1LC_1RE1LC_1RA1LF_0RA0RG_0LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9665_12 : ~halts (TM_from_str "1RB1LF_0LC---_0RD1RC_1LE1RC_1LA1RF_0LA0LG_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0LD1LC_1RE1LC_1RA1LF_0RA0RG_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9665_13 : ~halts (TM_from_str "1RB1LF_0LC---_0RD1RC_1LE1RC_1LA1RF_0LA0LG_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0LD1LC_1RE1LC_1RA1LF_0RA0RG_1LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9665_14 : ~halts (TM_from_str "1RB1LF_0LC---_0RD1RC_1LE1RG_0LA0RA_0LG1LE_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0LD1LC_1RE1LG_0RA0LA_0RG1RE_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
