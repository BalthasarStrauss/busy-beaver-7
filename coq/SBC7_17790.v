(* SBC7_17790.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17790) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17790_00 : ~halts (TM_from_str "1RB0LE_1LC1LD_1RF1RD_---0LA_1LB1LC_0RE0RG_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RD_1LF1LD_---0RA_1RB1RC_0LE0LG_1LF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17790_01 : ~halts (TM_from_str "1RB0LE_1LC1LG_1RF1RD_1RB0LA_1LB1LC_0RE0RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RG_1LF1LD_1LB0RA_1RB1RC_0LE0LC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C G [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17790_02 : ~halts (TM_from_str "1RB0LE_1LC1RB_1LE1RD_---0RB_1LD1LF_0LG0LA_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LB_1RE1LD_---0LB_1RD1RF_0RG0RA_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17790_03 : ~halts (TM_from_str "1RB0LE_1LC1RB_1LE1RD_0RE0RB_0RG1LF_0LE0LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LB_1RE1LD_0LE0LB_0LG1RF_0RE0RA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17790_04 : ~halts (TM_from_str "1RB0LE_1LC1RD_0RC0RB_1LA0RG_1LF---_1RG0LG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LD_0LC0LB_1RA0LG_1RF---_1LG0RG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17790_05 : ~halts (TM_from_str "1RB0LE_1LC1RE_0RA0LD_1LA1RC_0LC0LF_0RC0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_0LA0RD_1RA1LC_0RC0RF_0LC0RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_17790_06 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LD0LD_1LA1LG_1RF0RA_0LF1RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_1RD0RD_1RA1RG_1LF0LA_0RF1LB_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [1;1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_17790_07 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LF1LD_0LE0RB_0RA0LD_0LA0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_1RF1RD_0RE0LB_0LA0RD_0RA0RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E A [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17790_08 : ~halts (TM_from_str "1RB0LE_1LC1RE_1RE1LD_0LC1LF_0RA1LD_0LA0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LE_1LE1RD_0RC1RF_0LA1RD_0RA0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17790_09 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LA1RD_0LG0RB_1RA1LD_1RB---_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_0RA1LD_0RG0LB_1LA1RD_1LB---_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B A G [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17790_10 : ~halts (TM_from_str "1RB0LE_1LC1RF_0RA0LD_1LE1LG_0LC1LC_0LF0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_0LA0RD_1RE1RG_0RC1RC_0RF0LA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17790_11 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LB1RE_---1RE_0LF1LB_0RA1LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RD_1RB1LE_---1LE_0RF1RB_0LA1RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17790_12 : ~halts (TM_from_str "1RB0LE_1RC0LF_0LD0RB_0LA1LE_0RA1LF_1LG---_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RF_0RD0LB_0RA1RE_0LA1RF_1RG---_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C E [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17790_13 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD0RG_0RB0LA_1LA1LD_0LD1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RF_1RD0LG_0LB0RA_1RA1RD_0RD1LC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17790_14 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD0RG_1RB0LA_1LA0LF_0LD1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0RF_1RD0LG_1LB0RA_1RA0RF_0RD1LC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
