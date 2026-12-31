(* SBC7_12614.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12614) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12614_00 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RD0LB_0RB0RE_1RA1LG_0RD---_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12614_01 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RE0LD_1LE0LF_0RF0LB_0RA1LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12614_02 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0LC_1RE0LG_0RF1RE_0LG---_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12614_03 : ~halts (TM_from_str "1RB0RF_1RC0LC_1LD0LA_1LA0RE_0LD0RC_1LC0RG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RC_1RD0RA_1RA0LE_0RD0LC_1RC0LG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12614_04 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB1RE_0RE1LD_1RA1LB_1RA1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12614_05 : ~halts (TM_from_str "1RB0RF_1RC0LG_1LD0RG_1RA0LE_0RC1LF_0LB0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RG_1RD0LG_1LA0RE_0LC1RF_0RB0LC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12614_06 : ~halts (TM_from_str "1RB0RF_1RC1LE_1LD1RA_0RA1LB_1RF1RD_0LE0RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12614_07 : ~halts (TM_from_str "1RB0RF_1RC1LF_1LD1LA_0LB1RE_---0RC_0LG1RC_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RF_1RD1RA_0RB1LE_---0LC_0RG1LC_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12614_08 : ~halts (TM_from_str "1RB0RG_0LB0LC_0LD1LC_1RE1RA_0RF---_1LA1LG_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12614_09 : ~halts (TM_from_str "1RB0RG_0LC0RA_0RF0LD_0LE---_1RC1LB_1LG0RG_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LA_0LF0RD_0RE---_1LC1RB_1RG0LG_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12614_10 : ~halts (TM_from_str "1RB0RG_0LC0RA_1RD0LD_0RE0LF_1LB1RC_0RA1RE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12614_11 : ~halts (TM_from_str "1RB0RG_0LC0RB_1RE1LD_1RC0LE_0RF0LG_1LB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LB_1LE1RD_1LC0RE_0LF0RG_1RB0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12614_12 : ~halts (TM_from_str "1RB0RG_0LC0RE_1LE0LD_1LA---_1LF0RF_1LA1RG_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LE_1RE0RD_1RA---_1RF0LF_1RA1LG_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_12614_13 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RA1LD_1RE0LF_---0RC_0LA0RD_1LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LF_1LA1RD_1LE0RF_---0LC_0RA0LD_1RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_12614_14 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LD1RC_1RD0LB_0RF0RB_0RA0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.
