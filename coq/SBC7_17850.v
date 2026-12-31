(* SBC7_17850.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17850) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17850_00 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LA0LD_1RE0LC_0LD---_0RG0RD_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RA0RD_1LE0RC_0RD---_0LG0LD_1RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17850_01 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LD0LC_0LE0LE_1RA1LF_0RD0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RD0RC_0RE0RE_1LA1RF_0LD0LA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C F [0] [0] [0;1;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17850_02 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE0LD_0LC1RB_1LF0LA_1RE0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RE0RD_0RC1LB_1RF0RA_1LE0LD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17850_03 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE0LD_1LB1LF_1LA1RE_1LC1RA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RE0RD_1RB1RF_1RA1LE_1RC1LA_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17850_04 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RA0LD_1LE0LA_0RB---_1LG0RD_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1LA0RD_1RE0RA_0LB---_1RG0LD_0RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C D [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_17850_05 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RF1LD_0LE---_0LC1LE_1LG1RG_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1LF1RD_0RE---_0RC1RE_1RG1LG_0LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D E [1] [1] [0;1] [1] [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17850_06 : ~halts (TM_from_str "1RB0LG_1LC0RG_0RA0LD_1LE---_0RF1LC_0LB1LA_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LG_0LA0RD_1RE---_0LF1RC_0RB1RA_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17850_07 : ~halts (TM_from_str "1RB0LG_1LC0RG_0RA0LD_1LE---_1RF1LC_0LB1RF_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LG_0LA0RD_1RE---_1LF1RC_0RB1LF_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17850_08 : ~halts (TM_from_str "1RB0LG_1LC0RG_0RA0LD_1LE---_1RF1LC_0LF0RG_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LG_0LA0RD_1RE---_1LF1RC_0RF0LG_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17850_09 : ~halts (TM_from_str "1RB0LG_1LC0RG_0RA0LD_1LE0RE_0RF1LC_---1LA_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LG_0LA0RD_1RE0LE_0LF1RC_---1RA_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17850_10 : ~halts (TM_from_str "1RB0LG_1LC0RG_0RA0LD_1LE0RE_1RF1LC_---0RG_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LG_0LA0RD_1RE0LE_1LF1RC_---0LG_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17850_11 : ~halts (TM_from_str "1RB0LG_1LC0RG_1LE0LD_0LC---_1LF0LA_0RA0RB_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LG_1RE0RD_0RC---_1RF0RA_0LA0LB_0LA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17850_12 : ~halts (TM_from_str "1RB0LG_1LC0RG_1LE0LD_0LC---_1LF0LA_1LG0RA_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LG_1RE0RD_0RC---_1RF0RA_1RG0LA_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17850_13 : ~halts (TM_from_str "1RB0LG_1LC0RG_1LE0LD_0LC---_1LF0LE_0RA0RA_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LG_1RE0RD_0RC---_1RF0RE_0LA0LA_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17850_14 : ~halts (TM_from_str "1RB0LG_1LC0RG_1LE0LD_0LC---_1LF0LF_1RB0RA_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LG_1RE0RD_0RC---_1RF0RF_1LB0LA_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
