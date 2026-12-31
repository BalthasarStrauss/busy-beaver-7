(* SBC7_14134.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14134) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14134_00 : ~halts (TM_from_str "1RB0LF_0LC1LD_1RG0RD_1RE0LC_1LA1RB_1LD---_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_1LG0LD_1LE0RC_1RA1LB_1RD---_0RG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_14134_01 : ~halts (TM_from_str "1RB0LF_0LC1LE_0RD1RC_1LA0RG_0LB0LA_1RE---_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RE_0LD1LC_1RA0LG_0RB0RA_1LE---_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G B E [0] [0] [0;1;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14134_02 : ~halts (TM_from_str "1RB0LF_0LC1LE_1RG1RD_1LE---_0RE0RA_1LB1RC_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14134_03 : ~halts (TM_from_str "1RB0LF_0LC1LF_---0RD_1RE0LG_1LA0LG_1LD0LC_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RF_---0LD_1LE0RG_1RA0RG_1RD0RC_0RA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14134_04 : ~halts (TM_from_str "1RB0LF_0LC1LF_---0RD_1RE0LG_1LA1RB_1LD0LC_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RF_---0LD_1LE0RG_1RA1LB_1RD0RC_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14134_05 : ~halts (TM_from_str "1RB0LF_0LC1LF_---0RD_1RE0LG_1LA1RB_1LD0LC_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RF_---0LD_1LE0RG_1RA1LB_1RD0RC_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14134_06 : ~halts (TM_from_str "1RB0LF_0LC1LF_---0RD_1RE0LG_1LA1RB_1LD0LC_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RF_---0LD_1LE0RG_1RA1LB_1RD0RC_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14134_07 : ~halts (TM_from_str "1RB0LF_0LC1LF_---0RD_1RE0LG_1LA1RB_1LD0LC_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RF_---0LD_1LE0RG_1RA1LB_1RD0RC_0RA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14134_08 : ~halts (TM_from_str "1RB0LF_0LC1LF_---0RD_1RE0LG_1LA1RB_1LD0LC_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RF_---0LD_1LE0RG_1RA1LB_1RD0RC_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14134_09 : ~halts (TM_from_str "1RB0LF_0LC1LF_0LA0RD_1LE1LD_0RB---_0LG0RF_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RF_0RA0LD_1RE1RD_0LB---_0RG0LF_1LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14134_10 : ~halts (TM_from_str "1RB0LF_0LC1LF_0LA0RD_1RE0LC_1LA1RB_1LD0LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RF_0RA0LD_1LE0RC_1RA1LB_1RD0RG_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14134_11 : ~halts (TM_from_str "1RB0LF_0LC1LF_0LA0RD_1RE0LC_1LA1RB_1LD0LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RF_0RA0LD_1LE0RC_1RA1LB_1RD0RG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14134_12 : ~halts (TM_from_str "1RB0LF_0LC1LF_0LA0RD_1RE0LC_1LA1RB_1LD0LG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RF_0RA0LD_1LE0RC_1RA1LB_1RD0RG_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14134_13 : ~halts (TM_from_str "1RB0LF_0LC1LF_0LA0RD_1RE0LC_1LA1RB_1LD0RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RF_0RA0LD_1LE0RC_1RA1LB_1RD0LG_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14134_14 : ~halts (TM_from_str "1RB0LF_0LC1LF_0LA0RD_1RE0LC_1LA1RB_1LD1RG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RF_0RA0LD_1LE0RC_1RA1LB_1RD1LG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
