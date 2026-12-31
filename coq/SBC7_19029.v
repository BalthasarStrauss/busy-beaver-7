(* SBC7_19029.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19029) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19029_00 : ~halts (TM_from_str "1RB0RE_1LC0RC_0LE0LD_0RB0LF_1RD0LA_0LG1RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LC_0RE0RD_0LB0RF_1LD0RA_0RG1LD_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19029_01 : ~halts (TM_from_str "1RB0RE_1LC0RC_0LE0LD_0RB0LF_1RD0LA_0LG1RD_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LC_0RE0RD_0LB0RF_1LD0RA_0RG1LD_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19029_02 : ~halts (TM_from_str "1RB0RE_1LC0RC_0LE0LD_0RB0LF_1RD1RF_0LG0RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LC_0RE0RD_0LB0RF_1LD1LF_0RG0LC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C F A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=101010 d1a=1 *)
Lemma sbc7_19029_03 : ~halts (TM_from_str "1RB0RE_1LC0RC_1LD0LB_1LE0LA_1RF0RG_---0RA_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LC_1RD0RB_1RE0RA_1LF0LG_---0LA_0RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B C [1] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;0;1;0;1;0] [0;1;0;0;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=101010 d1a=1 *)
Lemma sbc7_19029_04 : ~halts (TM_from_str "1RB0RE_1LC0RC_1LD0LB_1LE0LA_1RF0RG_---0RA_0RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LC_1RD0RB_1RE0RA_1LF0LG_---0LA_0LD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B C [1] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;0;1;0;1;0] [0;1;0;0;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=101010 d1a=1 *)
Lemma sbc7_19029_05 : ~halts (TM_from_str "1RB0RE_1LC0RC_1LD0LB_1LE0LA_1RF1RG_---0RA_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LC_1RD0RB_1RE0RA_1LF1LG_---0LA_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B C [1] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;0;1;0;1;0] [0;1;0;0;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=101010 d1a=1 *)
Lemma sbc7_19029_06 : ~halts (TM_from_str "1RB0RE_1LC0RC_1LD0LB_1LE1LF_1RD0RF_0LB1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LC_1RD0RB_1RE1RF_1LD0LF_0RB1LG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B C [1] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;0;1;0;1;0] [0;1;0;0;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19029_07 : ~halts (TM_from_str "1RB0RE_1LC0RC_1LD0RD_1LA1RE_0RC0LF_1LC0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LC_1RD0LD_1RA1LE_0LC0RF_1RC0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19029_08 : ~halts (TM_from_str "1RB0RE_1LC0RC_1LD1LC_1RA0LF_0RB1RA_0LC0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LC_1RD1RC_1LA0RF_0LB1LA_0RC0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19029_09 : ~halts (TM_from_str "1RB0RE_1LC0RC_1LF0RD_1LA1RE_0RC0LB_1LA0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LC_1RF0LD_1RA1LE_0LC0RB_1RA0RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_19029_10 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA0LD_0LE0LD_0RF1RB_1LA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19029_11 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA0LD_0LE0LD_0RF1RG_1LA0RC_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19029_12 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA0LD_0LE0LD_0RF1RG_1LA0RC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19029_13 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA0LD_1RE0LD_0LF0RA_1LG1LD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19029_14 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RG0LD_0RE0LF_1RA1LC_1LE---_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E E C [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.
