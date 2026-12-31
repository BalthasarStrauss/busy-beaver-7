(* SBC7_14209.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14209) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14209_00 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RA0LD_1LE0RA_1LA0LG_1LE0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_1LA0RD_1RE0LA_1RA0RG_1RE0LA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14209_01 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RC0RD_1LF1LE_0RB1LD_0LE1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_1LC0LD_1RF1RE_0LB1RD_0RE1LG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14209_02 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RE0LD_0RD1LA_1LD1RB_1LG0LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_1LE0RD_0LD1RA_1RD1LB_1RG0RC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A C [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14209_03 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RE0LD_0RD1LA_1LD1RB_1LG0LC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_1LE0RD_0LD1RA_1RD1LB_1RG0RC_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14209_04 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RG1LD_0LE0LA_0RF---_0RF0LC_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_1LG1RD_0RE0RA_0LF---_0LF0RC_1LB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14209_05 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RG1LD_1LE0LA_1RD---_0RF0LC_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_1LG1RD_1RE0RA_1LD---_0LF0RC_1LB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14209_06 : ~halts (TM_from_str "1RB0LF_1LC0RC_0LD0LC_1RE0LE_0RA0LE_1LG0RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14209_07 : ~halts (TM_from_str "1RB0LF_1LC0RC_0LD0LC_1RE0LE_0RA1RB_1LG0RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14209_08 : ~halts (TM_from_str "1RB0LF_1LC0RC_0LD0LC_1RE0LE_0RA1RC_1LG0RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14209_09 : ~halts (TM_from_str "1RB0LF_1LC0RC_0LE0RD_0RB1LA_1RD1LE_1LB0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LC_0RE0LD_0LB1RA_1LD1RE_1RB0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14209_10 : ~halts (TM_from_str "1RB0LF_1LC0RC_0LE0RD_1LA0RD_1RD0LG_0RD1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LC_0RE0LD_1RA0LD_1LD0RG_0LD1RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14209_11 : ~halts (TM_from_str "1RB0LF_1LC0RC_0LG0RD_1LA0RE_0LF---_0RD1LC_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LC_0RG0LD_1RA0LE_0RF---_0LD1RC_1LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14209_12 : ~halts (TM_from_str "1RB0LF_1LC0RC_0LG1RD_0RB0LE_0LA1RE_0LG---_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LC_0RG1LD_0LB0RE_0RA1LE_0RG---_1LD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14209_13 : ~halts (TM_from_str "1RB0LF_1LC0RC_0RD0LC_1LE0RA_1RA1RB_---1LG_1RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14209_14 : ~halts (TM_from_str "1RB0LF_1LC0RC_1LE1RD_1RA0RC_1LA0LD_0RB0LG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [1] [1] [1] [0;1;0;1] [0;1;1;1] [1;1;1;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.
