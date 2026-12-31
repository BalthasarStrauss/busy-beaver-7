(* SBC7_19548.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19548) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19548_00 : ~halts (TM_from_str "1RB1LD_0LB0LC_1LD0RG_1LE0LA_1RF---_1RC1RF_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19548_01 : ~halts (TM_from_str "1RB1LD_0LB0RC_0LD1LB_0RE0LG_1RF0LC_1LD0RC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB0LC_0RD1RB_0LE0RG_1LF0RC_1RD0LC_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19548_02 : ~halts (TM_from_str "1RB1LD_0LB0RC_0RD0LG_1LE1LA_0LF0LE_1RG1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB0LC_0LD0RG_1RE1RA_0RF0RE_1LG1RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [0] [0;1] [0] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19548_03 : ~halts (TM_from_str "1RB1LD_0LB0RC_1LD1RG_0LE---_0RF0LG_1LA0RE_1RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19548_04 : ~halts (TM_from_str "1RB1LD_0LB0RC_1LD1RG_0LE0RF_1RF0LA_0RC---_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19548_05 : ~halts (TM_from_str "1RB1LD_0LB0RC_1LD1RG_0LE0RF_1RF0LA_0RC---_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19548_06 : ~halts (TM_from_str "1RB1LD_0LB0RC_1LD1RG_0LE0RF_1RF0LA_0RC---_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_19548_07 : ~halts (TM_from_str "1RB1LD_0LB0RC_1RD1LD_0LE0RF_1LC0LE_1RA1RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB0LC_1LD1RD_0RE0LF_1RC0RE_1LA1LG_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19548_08 : ~halts (TM_from_str "1RB1LD_0LB1LC_0RD0RE_1LF1RE_0RC0RG_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1RC_0LD0LE_1RF1LE_0LC0LG_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19548_09 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD---_0LE0RG_0RF1LE_1LG0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD---_0RE0LG_0LF1RE_1RG0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19548_10 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD---_1RE0LG_1LF1RB_0LA0LF_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD---_1LE0RG_1RF1LB_0RA0RF_0RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19548_11 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD---_1RE1LG_1LF1RB_0LA0LF_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD---_1LE1RG_1RF1LB_0RA0RF_1LF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D A F [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19548_12 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD0LG_1LE0RE_0LA1RF_0LB0LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD0RG_1RE0LE_0RA1LF_0RB0RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19548_13 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD1LF_1LE0RE_0LA1RB_0LA0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD1RF_1RE0LE_0RA1LB_0RA0RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19548_14 : ~halts (TM_from_str "1RB1LD_0LB1RC_0RD1RE_1LE0RE_0LA1LF_0RB0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RB1LC_0LD1LE_1RE0LE_0RA1RF_0LB0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
