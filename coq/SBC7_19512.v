(* SBC7_19512.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19512) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_19512_00 : ~halts (TM_from_str "1RB1LC_1LA1LF_0LD0LE_1LE1LB_1LF---_0RD1RG_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_0RD0RE_1RE1RB_1RF---_0LD1LG_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C B [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19512_01 : ~halts (TM_from_str "1RB1LC_1LA1LF_0LD0LE_1RE---_0LB1RG_1LE0RE_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_0RD0RE_1LE---_0RB1LG_1RE0LE_0LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19512_02 : ~halts (TM_from_str "1RB1LC_1LA1LF_0LD0LG_1LE1LB_1LB0RF_0RD1RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_0RD0RG_1RE1RB_1RB0LF_0LD1LE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19512_03 : ~halts (TM_from_str "1RB1LC_1LA1LF_0LD0LG_1RE---_0RF0LC_1LG0RG_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_0RD0RG_1LE---_0LF0RC_1RG0LG_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19512_04 : ~halts (TM_from_str "1RB1LC_1LA1LF_0LD0RC_1LE---_0RF0RC_1LG1RE_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_0RD0LC_1RE---_0LF0LC_1RG1LE_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19512_05 : ~halts (TM_from_str "1RB1LC_1LA1LF_0LD1LE_0RE0LA_1LB0LD_---0RG_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_0RD1RE_0LE0RA_1RB0RD_---0LG_0LC1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C D [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19512_06 : ~halts (TM_from_str "1RB1LC_1LA1LF_0LD1LE_1LE---_0RF0RC_1LG1RE_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_0RD1RE_1RE---_0LF0LC_1RG1LE_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19512_07 : ~halts (TM_from_str "1RB1LC_1LA1LF_0LD1LG_1LE1LB_1LB0RF_0RD1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_0RD1RG_1RE1RB_1RB0LF_0LD1LE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19512_08 : ~halts (TM_from_str "1RB1LC_1LA1LF_0LD1LG_1LE1LB_1LB0RF_0RD1RE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_0RD1RG_1RE1RB_1RB0LF_0LD1LE_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19512_09 : ~halts (TM_from_str "1RB1LC_1LA1LF_0RD0LB_0RB0LE_0LC---_1RG1LD_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_0LD0RB_0LB0RE_0RC---_1LG1RD_1RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19512_10 : ~halts (TM_from_str "1RB1LC_1LA1LF_1LD1LE_0RC0LA_1LB0LD_---0RG_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_1RD1RE_0LC0RA_1RB0RD_---0LG_0LE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C D [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19512_11 : ~halts (TM_from_str "1RB1LC_1LA1LF_1LD1LE_0RE0LA_1LB0LD_---0RG_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_1RD1RE_0LE0RA_1RB0RD_---0LG_0LC1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D C [1] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19512_12 : ~halts (TM_from_str "1RB1LC_1LA1LF_1RD---_0LF0RE_0RG1LA_1LE0LD_0RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RF_1LD---_0RF0LE_0LG1RA_1RE0RD_0LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G F D [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_19512_13 : ~halts (TM_from_str "1RB1LC_1LA1LF_1RD1LE_---0LE_1RF1LA_1RG0RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19512_14 : ~halts (TM_from_str "1RB1LC_1LA1LG_0LD---_1RD0LE_0LB1RF_0RG0LD_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA1RG_0RD---_1LD0RE_0RB1LF_0LG0RD_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
