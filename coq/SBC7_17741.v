(* SBC7_17741.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17741) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17741_00 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RG0LD_1LA0LG_1LE0RF_0LC1RB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LG0RD_1RA0RG_1RE0LF_0RC1LB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17741_01 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LD0LC_1RB1LE_0RA0LB_1LG---_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_1RD0RC_1LB1RE_0LA0RB_1RG---_1RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17741_02 : ~halts (TM_from_str "1RB0LF_1LC1RF_---0RD_0LA1RE_1LA1RB_1LG0RG_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LF_---0LD_0RA1LE_1RA1LB_1RG0LG_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17741_03 : ~halts (TM_from_str "1RB0LF_1LC1RF_0LA0RD_0RA1RE_1LA1RB_1LG---_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LF_0RA0LD_0LA1LE_1RA1LB_1RG---_1RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17741_04 : ~halts (TM_from_str "1RB0LF_1LC1RF_1LD1RC_1LE1LE_0RA0LD_0LG---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LF_1RD1LC_1RE1RE_0LA0RD_0RG---_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17741_05 : ~halts (TM_from_str "1RB0LF_1LC1RG_0RA0LD_1LE---_1RF1LC_0LC0RF_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LG_0LA0RD_1RE---_1LF1RC_0RC0LF_0RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17741_06 : ~halts (TM_from_str "1RB0LF_1RC0LA_1LD1RE_1LB0LD_0LF0RG_0LD0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RA_1RD1LE_1RB0RD_0RF0LG_0RD0LA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17741_07 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB1LF_0LA0RE_0LC1RG_0RE1LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB1RF_0RA0LE_0RC1LG_0LE1RD_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17741_08 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB1RF_---1LE_0LA0RE_1LG1LB_0RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB1LF_---1RE_0RA0LE_1RG1RB_0LE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17741_09 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB1RF_---1LE_0LA0RE_1LG1LB_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB1LF_---1RE_0RA0LE_1RG1RB_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17741_10 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RC_0LB1LE_1LA0LD_1LA1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LC_0RB1RE_1RA0RD_1RA1RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17741_11 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LD0RG_1RF0LE_1LF1LA_1RB0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LD_1RD0LG_1LF0RE_1RF1RA_1LB0RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A D [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17741_12 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LD1LE_0RA0LD_1LA1LE_0LE0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LD_1RD1RE_0LA0RD_1RA1RE_0RE0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=00110 d1a=- *)
Lemma sbc7_17741_13 : ~halts (TM_from_str "1RB0LF_1RC0RE_0RD1RG_1LA1LA_1LF0RA_1LD0LE_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_0LD1LG_1RA1RA_1RF0LA_1RD0RE_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [0] [1] [0;0;1;1;1] [0;0;1;1;0] [0;0;1;1;1] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17741_14 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD---_1LA1LD_0RA0LE_0LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD---_1RA1RD_0LA0RE_0RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
