(* SBC7_17555.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17555) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17555_00 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD0LB_0LE0LA_0RA0RF_0LE0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RD0RB_0RE0RA_0LA0LF_0RE0LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17555_01 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LE0LD_0LC0RE_0RF0LA_1RB1LF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RE0RD_0RC0LE_0LF0RA_1LB1RF_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17555_02 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RE0LD_1LA---_0LF1LE_0RA0RE_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1LE0RD_1RA---_0RF1RE_0LA0LE_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17555_03 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RE0LD_1LA---_0LF1LE_0RG0RA_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1LE0RD_1RA---_0RF1RE_0LG0LA_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17555_04 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LE1LD_0LE0LA_1RA1LB_---0RG_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_0RE1RD_0RE0RA_1LA1RB_---0LG_0RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17555_05 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RE0LD_1LE1LE_1LA0LG_1RB0RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_0LE0RD_1RE1RE_1RA0RG_1LB0LC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_17555_06 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE0LD_1LB0LG_1RF---_0RA1RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RE0RD_1RB0RG_1LF---_0LA1LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C F [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_17555_07 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RG0LD_0LE---_1LF1LA_0RA0LB_0RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1LG0RD_0RE---_1RF1RA_0LA0RB_0LC1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F G [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17555_08 : ~halts (TM_from_str "1RB0LG_1LC0RG_---0LD_0LE0RC_1LF1LD_0RG0LA_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LG_---0RD_0RE0LC_1RF1RD_0LG0RA_0LA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17555_09 : ~halts (TM_from_str "1RB0LG_1LC0RG_0LB1RD_1RB1LE_0RA0LF_1LD---_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LG_0RB1LD_1LB1RE_0LA0RF_1RD---_0RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17555_10 : ~halts (TM_from_str "1RB0LG_1LC0RG_0RA0LD_1LE0RE_1RF1LC_---0RA_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LG_0LA0RD_1RE0LE_1LF1RC_---0LA_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17555_11 : ~halts (TM_from_str "1RB0LG_1LC0RG_1LE0LD_0LC---_0LF0LE_0RA0RE_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LG_1RE0RD_0RC---_0RF0RE_0LA0LE_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_17555_12 : ~halts (TM_from_str "1RB0LG_1LC1LB_1RF0LD_1LE1LE_0LC1RB_0RG1RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RB_1LF0RD_1RE1RE_0RC1LB_0LG1LA_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_17555_13 : ~halts (TM_from_str "1RB0LG_1LC1LE_0RF0LD_1LA0RC_0RF0LE_1RD1LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RE_0LF0RD_1RA0LC_0LF0RE_1LD1RF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B A [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17555_14 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RF0LD_1LA---_0LB0RE_1LF0RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RE_1LF0RD_1RA---_0RB0LE_1RF0LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
