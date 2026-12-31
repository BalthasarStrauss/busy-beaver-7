(* SBC7_16537.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16537) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16537_00 : ~halts (TM_from_str "1RB1LG_0RC1RG_1LD1RF_0LE0RB_1RB0LB_0RD0LA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_16537_01 : ~halts (TM_from_str "1RB1LG_0RC1RG_1RD0LA_0RE0LA_1RF1LC_0LE---_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_16537_02 : ~halts (TM_from_str "1RB1LG_0RC1RG_1RD0LA_0RE1RF_1LC0LD_0LC---_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_16537_03 : ~halts (TM_from_str "1RB1LG_0RC1RG_1RD0LA_0RE1RF_1LC1LC_0LC---_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16537_04 : ~halts (TM_from_str "1RB1LG_1LB0LC_0LD1RE_1RE1LF_0RF0LA_1LC0RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RB0RC_0RD1LE_1LE1RF_0LF0RA_1RC0LC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16537_05 : ~halts (TM_from_str "1RB1LG_1LB0LC_1RD0RF_0RE0RD_0LA1RC_0LE---_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16537_06 : ~halts (TM_from_str "1RB1LG_1LB0LC_1RD1LE_0RE0LF_0LA0RF_0LC1LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RB0RC_1LD1RE_0LE0RF_0RA0LF_0RC1RD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16537_07 : ~halts (TM_from_str "1RB1LG_1LB0LC_1RD1LE_0RE0LF_0LA1LC_0LC0RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RB0RC_1LD1RE_0LE0RF_0RA1RC_0RC0LC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16537_08 : ~halts (TM_from_str "1RB1LG_1LB0RC_0RA1LD_0LE1LA_0LF0RA_1LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RB0LC_0LA1RD_0RE1RA_0RF0LA_1RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16537_09 : ~halts (TM_from_str "1RB1LG_1LB0RC_0RA1LD_0LE1LA_0LF0RG_1LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RB0LC_0LA1RD_0RE1RA_0RF0LG_1RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16537_10 : ~halts (TM_from_str "1RB1LG_1LB0RC_0RE1RD_1LE---_1LG1RF_1RC0LA_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16537_11 : ~halts (TM_from_str "1RB1LG_1LB0RC_1LF1RD_0RE1LE_1LA0RG_0LD---_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16537_12 : ~halts (TM_from_str "1RB1LG_1LB1LC_1LD0LG_1LE0RA_1RF0LC_0LD0RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RB1RC_1RD0RG_1RE0LA_1LF0RC_0RD0LC_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1111 *)
Lemma sbc7_16537_13 : ~halts (TM_from_str "1RB1LG_1LB1LC_1LD0RA_1RE1LF_0RF0RB_1LA0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RB1RC_1RD0LA_1LE1RF_0LF0LB_1RA0LC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16537_14 : ~halts (TM_from_str "1RB1LG_1LB1LC_1LD1LF_0LE0LC_1LA0RA_0RE0RD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RB1RC_1RD1RF_0RE0RC_1RA0LA_0LE0LD_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
