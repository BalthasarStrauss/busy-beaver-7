(* SBC7_13325.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13325) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=1 *)
Lemma sbc7_13325_00 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_1RE1LG_1LE1LA_0RE1RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_1LE1RG_1RE1RA_0LE1LD_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13325_01 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0RD_1LA0LE_0LD---_1RG0RA_1LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0LD_1RA0RE_0RD---_1LG0LA_1RG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13325_02 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0RD_1LA0LE_0LD---_1RG0RF_1LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0LD_1RA0RE_0RD---_1LG0LF_1RG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13325_03 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA1LD_0RE---_0LC1LC_1RB0RG_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA1RD_0LE---_0RC1RC_1LB0LG_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13325_04 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA1LD_1LE---_0LB1LG_0LG1RE_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA1RD_1RE---_0RB1RG_0RG1LE_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13325_05 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA1LD_1LE---_0LB1LG_0LG1RE_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA1RD_1RE---_0RB1RG_0RG1LE_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13325_06 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA1RD_---0LE_0RA0LC_1RG0RA_1LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA1LD_---0RE_0LA0RC_1LG0LA_1RE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13325_07 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA1RD_---0LE_0RA0LC_1RG0RF_1LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA1LD_---0RE_0LA0RC_1LG0LF_1RE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13325_08 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA1RD_---0LE_0RG0LC_1LE0RF_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA1LD_---0RE_0LG0RC_1RE0LF_1LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13325_09 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA1RD_---0LE_1LA0LC_1RG0RA_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA1LD_---0RE_1RA0RC_1LG0LA_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13325_10 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA1RD_---0LE_1LA0LC_1RG0RF_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA1LD_---0RE_1RA0RC_1LG0LF_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13325_11 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA1RD_---0LE_1RA0LC_1RG0RA_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA1LD_---0RE_1LA0RC_1LG0LA_1RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13325_12 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA1RD_---0LE_1RA0LC_1RG0RF_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA1LD_---0RE_1LA0RC_1LG0LF_1RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13325_13 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA1RD_1LA0LE_---0LD_1RG0RF_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA1LD_1RA0RE_---0RD_1LG0LF_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_13325_14 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LE0LD_0LB---_1LF0RC_1LA0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RE0RD_0RB---_1RF0LC_1RA0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B D [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.
