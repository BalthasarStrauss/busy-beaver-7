(* SBC7_19983.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19983) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19983_00 : ~halts (TM_from_str "1RB1LG_1LC1RB_1RE0RD_0RB1RC_1RF0LA_1RD---_1RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_19983_01 : ~halts (TM_from_str "1RB1LG_1LC1RD_0LE1LA_1LA0RE_0RF1RB_1LA---_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LD_0RE1RA_1RA0LE_0LF1LB_1RA---_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D G A [1] [1] [1;0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_19983_02 : ~halts (TM_from_str "1RB1LG_1LC1RD_0LE1LA_1LA0RE_1RF1RB_1LE---_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LD_0RE1RA_1RA0LE_1LF1LB_1RE---_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D G A [1] [1] [1;0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_19983_03 : ~halts (TM_from_str "1RB1LG_1LC1RD_0LE1LA_1LA0RE_1RF1RB_1RD---_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LD_0RE1RA_1RA0LE_1LF1LB_1LD---_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D G A [1] [1] [1;0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19983_04 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LA0LC_0LE0LE_0LF1RF_0RA---_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LD_1RA0RC_0RE0RE_0RF1LF_0LA---_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19983_05 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LA0LC_0LE0RG_0LF1RF_0RA---_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LD_1RA0RC_0RE0LG_0RF1LF_0LA---_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19983_06 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LA0LC_1LB0LE_0LF1RF_0RA---_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LD_1RA0RC_1RB0RE_0RF1LF_0LA---_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19983_07 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LA0LC_1LE0RE_1RB1RF_---0RA_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LD_1RA0RC_1RE0LE_1LB1LF_---0LA_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19983_08 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LA0LC_1RE0RE_0LG1LF_---0LG_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LD_1RA0RC_1LE0LE_0RG1RF_---0RG_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D G C [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_19983_09 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LA1RD_---0RE_1RF1RC_0RB0LB_0LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F E [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19983_10 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LD0LC_1LA1LF_0RA0RA_0LE0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_0RD0RC_1RA1RF_0LA0LA_0RE0RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_19983_11 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LD0LC_1LA1LF_0RA0RA_0LE0LB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_0RD0RC_1RA1RF_0LA0LA_0RE0RB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D C [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19983_12 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LD0LC_1LA1LF_0RA0RA_0LE0LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_0RD0RC_1RA1RF_0LA0LA_0RE0RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19983_13 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LD0LC_1LA1LF_0RA0RA_0RA0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_0RD0RC_1RA1RF_0LA0LA_0LA0RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19983_14 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LD0LC_1LA1LF_0RA0RA_1RB0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_0RD0RC_1RA1RF_0LA0LA_1LB0RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.
