(* SBC7_14379.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14379) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14379_00 : ~halts (TM_from_str "1RB0LG_1LC0LF_1RE0LD_1LB0RC_1RB0RE_0LA0RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RF_1LE0RD_1RB0LC_1LB0LE_0RA0LB_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14379_01 : ~halts (TM_from_str "1RB0LG_1LC0LG_---1RD_1RF0LE_0LA0RD_1LB1RB_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RG_---1LD_1LF0RE_0RA0LD_1RB1LB_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14379_02 : ~halts (TM_from_str "1RB0LG_1LC0LG_0LD1LD_0LE0LC_0LF0RF_1RG---_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RG_0RD1RD_0RE0RC_0RF0LF_1LG---_1LD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14379_03 : ~halts (TM_from_str "1RB0LG_1LC0LG_0RA0LD_1LE0LA_0LF1LA_0RA---_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_14379_04 : ~halts (TM_from_str "1RB0LG_1LC0LG_0RA0LD_1LE0LE_0LF1LA_0RA---_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14379_05 : ~halts (TM_from_str "1RB0LG_1LC0LG_1LE0LD_0LE---_1RF0LG_1LA0RF_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RG_1RE0RD_0RE---_1LF0RG_1RA0LF_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_14379_06 : ~halts (TM_from_str "1RB0LG_1LC0LG_1RE0LD_0RC1LA_1RB1RF_0RD---_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [0;0] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14379_07 : ~halts (TM_from_str "1RB0LG_1LC0LG_1RF1LD_0RE1RA_0RF0LB_0LB0RA_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14379_08 : ~halts (TM_from_str "1RB0LG_1LC0LG_1RF1LD_0RE1RA_0RF0LB_1LD0RA_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14379_09 : ~halts (TM_from_str "1RB0LG_1LC0LG_1RF1LD_0RE1RA_0RF0LE_0LB0RA_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14379_10 : ~halts (TM_from_str "1RB0LG_1LC0RA_0LD0LD_1LE0RE_1RF0LC_0LE1RA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0RD0RD_1RE0LE_1LF0RC_0RE1LA_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14379_11 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RA0LD_0RE---_0LF1LE_1LA0LC_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LA0RD_0LE---_0RF1RE_1RA0RC_1LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14379_12 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RA0LD_1LE---_1RB0LF_0LC0RD_1LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LA0RD_1RE---_1LB0RF_0RC0LD_1RG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14379_13 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RA0LD_1LE---_1RB0LF_0LC0RE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LA0RD_1RE---_1LB0RF_0RC0LE_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14379_14 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RA0LD_1LE---_1RE0LF_0LC1RC_1LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0LA0RD_1RE---_1LE0RF_0RC1LC_1RG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
