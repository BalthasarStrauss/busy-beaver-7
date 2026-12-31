(* SBC7_17550.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17550) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17550_00 : ~halts (TM_from_str "1RB0LF_1LC1RG_0RA0LD_1LE1LA_1LF1LC_0LC---_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LG_0LA0RD_1RE1RA_1RF1RC_0RC---_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17550_01 : ~halts (TM_from_str "1RB0LF_1RC0LA_1LD0RE_1LB0LD_1RB0RF_0LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RA_1RD0LE_1RB0RD_1LB0LF_0RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17550_02 : ~halts (TM_from_str "1RB0LF_1RC0LA_1LD0RE_1LB0LD_1RB0RF_0LD1RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RA_1RD0LE_1RB0RD_1LB0LF_0RD1LG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17550_03 : ~halts (TM_from_str "1RB0LF_1RC0LA_1LD0RE_1LB0LD_1RB0RG_0LD0RE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RA_1RD0LE_1RB0RD_1LB0LG_0RD0LE_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17550_04 : ~halts (TM_from_str "1RB0LF_1RC0LA_1LD0RE_1LB0LD_1RB0RG_1RG0RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RA_1RD0LE_1RB0RD_1LB0LG_1LG0LE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=011010 d1=101010 d1a=- *)
Lemma sbc7_17550_05 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD0LE_1LA1LC_1LF0RE_0LB1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD0RE_1RA1RC_1RF0LE_0RB1RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B B E [1] [0] [0;1;0;1] [0] [0;1;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_17550_06 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RF_1LE0LD_0LA1LG_1RE0RA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LF_1RE0RD_0RA1RG_1LE0LA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;1;1;1;0;0] [1;1;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17550_07 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD1RB_---0LE_1LG1LA_1LE0LD_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD1LB_---0RE_1RG1RA_1RE0RD_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17550_08 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LD1RG_1RA0LE_1LF1LA_1RB0LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LD_1RD1LG_1LA0RE_1RF1RA_1LB0RD_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A D [1] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=00110 d1a=- *)
Lemma sbc7_17550_09 : ~halts (TM_from_str "1RB0LF_1RC0RE_0RD1LA_1LA1RG_1LF0RA_1LD0LE_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_0LD1RA_1RA1LG_1RF0LA_1RD0RE_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [0] [1] [0;0;1;1;1] [0;0;1;1;0] [0;0;1;1;1] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17550_10 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LC1RD_1LA1LD_0RA0LE_0LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RC1LD_1RA1RD_0LA0RE_0RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17550_11 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0LD_1LA1LD_0RA1RB_0LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0RD_1RA1RD_0LA1LB_0RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17550_12 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1LA_1LA1LD_0RC1RB_0LD0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD1RA_1RA1RD_0LC1LB_0RD0RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17550_13 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1LB_1RB1LE_0RA0LD_0LG---_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD1RB_1LB1RE_0LA0RD_0RG---_1RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17550_14 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1RC_0LE1LE_0RA0LD_0LG---_1LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD1LC_0RE1RE_0LA0RD_0RG---_1RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
