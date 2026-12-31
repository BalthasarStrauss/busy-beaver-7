(* SBC7_17597.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17597) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17597_00 : ~halts (TM_from_str "1RB0LD_1LC0RE_---1LD_1LE1LF_1RB1LA_1LG0RA_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_---1RD_1RE1RF_1LB1RA_1RG0LA_0LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17597_01 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LD0LC_0LE0LF_1RA1LD_0RG0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LE_1RD0RC_0RE0RF_1LA1RD_0LG0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17597_02 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LA0LD_1LE1LG_1LA0LC_1RB0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0RA0RD_1RE1RG_1RA0RC_1LB0LA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17597_03 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RD1LD_1LE0LC_1LA1RA_---0RG_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0LD1RD_1RE0RC_1RA1LA_---0LG_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17597_04 : ~halts (TM_from_str "1RB0LD_1LC0RG_0RF1LD_1LE1LF_0LB1RG_---0RA_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_0LF1RD_1RE1RF_0RB1LG_---0LA_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0111 d1=0011 d1a=001 *)
Lemma sbc7_17597_05 : ~halts (TM_from_str "1RB0LD_1LC0RG_1LA1LD_0LE---_1RF1LB_0RA1LB_1RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LG_1RA1RD_0RE---_1LF1RB_0LA1RB_1LC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B D [1] [1] [0;1] [1] [0;1;1;1] [0;0;1;1] [0;1;0;1] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17597_06 : ~halts (TM_from_str "1RB0LD_1LC1LC_0RE1LD_1LB1LA_1RG0RF_---1RE_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RC_0LE1RD_1RB1RA_1LG0LF_---1LE_1RD1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G A D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17597_07 : ~halts (TM_from_str "1RB0LD_1LC1LG_1RF1RA_0LE0LE_1LB1LC_0RE0RC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RG_1LF1LA_0RE0RE_1RB1RC_0LE0LC_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C G [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17597_08 : ~halts (TM_from_str "1RB0LD_1LC1LG_1RF1RA_1RB0LE_1LB1LC_0RE0RC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RG_1LF1LA_1LB0RE_1RB1RC_0LE0LC_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C G [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17597_09 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LG1LD_1LA1LF_0LF1RE_0LB0RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LE_1RG1RD_1RA1RF_0RF1LE_0RB0LA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17597_10 : ~halts (TM_from_str "1RB0LD_1LC1RF_0RB0RA_1LE0LG_1LB1LD_1RA0LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_0LB0LA_1RE0RG_1RB1RD_1LA0RC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G D [1] [0] [1] [0] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17597_11 : ~halts (TM_from_str "1RB0LD_1LC1RF_0RF1LD_1LE1LG_0LB0LD_0LG1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_0LF1RD_1RE1RG_0RB0RD_0RG1LF_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17597_12 : ~halts (TM_from_str "1RB0LD_1RC---_1LC1RD_0LF1LE_0RE0LF_0RA1LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RC1LD_0RF1RE_0LE0RF_0LA1RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=110 d1=010 d1a=- *)
Lemma sbc7_17597_13 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LD1RA_1LG0RB_1LF1LD_0LD1LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RE_1RD1LA_1RG0LB_1RF1RD_0RD1RE_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D E [1] [1] [1] [1] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17597_14 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RD_0LA1LE_0LF1LB_1LG0LB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LD_0RA1RE_0RF1RB_1RG0RB_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;1;0] 15000%N. Qed.
