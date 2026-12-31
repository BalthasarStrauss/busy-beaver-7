(* SBC7_14900.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14900) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14900_00 : ~halts (TM_from_str "1RB0RE_1LC---_1RA1RD_0RE0LD_1LF1RG_1LC0RD_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=000111 d1=100111 d1a=1 *)
Lemma sbc7_14900_01 : ~halts (TM_from_str "1RB0RE_1LC---_1RE1LD_0LB1RF_1LD1RC_0LG0RG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C G [1] [1] [0;1;1] [1] [0;0;0;1;1;1] [1;0;0;1;1;1] [0;1;1;0;1;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14900_02 : ~halts (TM_from_str "1RB0RE_1LC---_1RF1LD_1RA0LF_0RF1LF_0RG0LA_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14900_03 : ~halts (TM_from_str "1RB0RE_1LC0LA_---1LD_0LE1LG_1RF0LA_1RB1RD_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RA_---1RD_0RE1RG_1LF0RA_1LB1LD_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14900_04 : ~halts (TM_from_str "1RB0RE_1LC0LA_0LD0RC_1RE1LF_0RB---_0LG1LA_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RA_0RD0LC_1LE1RF_0LB---_0RG1RA_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14900_05 : ~halts (TM_from_str "1RB0RE_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14900_06 : ~halts (TM_from_str "1RB0RE_1LC0LA_0RF0LD_1RA0LG_1RC---_0LD0RA_1RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14900_07 : ~halts (TM_from_str "1RB0RE_1LC0LA_0RF0LD_1RA1LG_1RC---_0LD0RA_0LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14900_08 : ~halts (TM_from_str "1RB0RE_1LC0LA_1LG1LD_1RA0LC_0LD0RF_0RG---_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RA_1RG1RD_1LA0RC_0RD0LF_0LG---_1RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14900_09 : ~halts (TM_from_str "1RB0RE_1LC0LA_1RB0LD_0LE0LC_1RF1LB_0LE1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RA_1LB0RD_0RE0RC_1LF1RB_0RE1LG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14900_10 : ~halts (TM_from_str "1RB0RE_1LC0LA_1RB0LD_0LE0LD_1RF1LB_0LE1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RA_1LB0RD_0RE0RD_1LF1RB_0RE1LG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14900_11 : ~halts (TM_from_str "1RB0RE_1LC0LB_---1LD_1RE0LG_1LF1RE_1LD1LG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RB_---1RD_1LE0RG_1RF1LE_1RD1RG_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [1] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14900_12 : ~halts (TM_from_str "1RB0RE_1LC0LB_---1LD_1RE0LG_1LF1RE_1RE1LG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RB_---1RD_1LE0RG_1RF1LE_1LE1RG_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [1] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101001 d1a=1 *)
Lemma sbc7_14900_13 : ~halts (TM_from_str "1RB0RE_1LC0LB_0LD1LB_1LE0LA_1LF1RG_0RE---_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RB_0RD1RB_1RE0RA_1RF1LG_0LE---_0LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;0;0;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=100010 d1=110010 d1a=11 *)
Lemma sbc7_14900_14 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LE0RD_1LB1RE_0RC0RF_1LG0LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RB_1RE0LD_1RB1LE_0LC0LF_1RG0RF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E B [0] [1] [1;0;0] [1] [1;0;0;0;1;0] [1;1;0;0;1;0] [1;0;0;1;0;0] [1;1] [0;0;1;0] 15000%N. Qed.
