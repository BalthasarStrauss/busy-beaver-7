(* SBC7_19847.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19847) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_19847_00 : ~halts (TM_from_str "1RB1LF_0LC0RG_1LF0LD_0RE---_1LC0RA_1RB0LB_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LG_1RF0RD_0LE---_1RC0LA_1LB0RB_1RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19847_01 : ~halts (TM_from_str "1RB1LF_0LC0RG_1RE0LD_1LC---_0RA1LE_1RG1LA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F G [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19847_02 : ~halts (TM_from_str "1RB1LF_0LC1LA_1LD0RD_1RE---_0LA0RG_1RE0LB_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19847_03 : ~halts (TM_from_str "1RB1LF_0LC1LB_0RC1RD_1RE0RC_1LA0LC_0LG0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RB_0LC1LD_1LE0LC_1RA0RC_0RG0RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19847_04 : ~halts (TM_from_str "1RB1LF_0LC1LB_1LE1RD_0RC0LE_0LA0RA_0LD1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RB_1RE1LD_0LC0RE_0RA0LA_0RD1RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19847_05 : ~halts (TM_from_str "1RB1LF_0LC1LC_1LG1RD_1RE0RC_1LA0LC_0LE0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RC_1RG1LD_1LE0LC_1RA0RC_0RE0RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19847_06 : ~halts (TM_from_str "1RB1LF_0LC1LD_---1RD_1LE0RC_1LA1RE_1LG0LG_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RD_---1LD_1RE0LC_1RA1LE_1RG0RG_1RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19847_07 : ~halts (TM_from_str "1RB1LF_0LC1LD_0LA1RD_0RE0LG_1LC0RC_0LD0RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RD_0RA1LD_0LE0RG_1RC0LC_0RD0LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19847_08 : ~halts (TM_from_str "1RB1LF_0LC1LD_0LA1RD_0RE0LG_1LC0RC_0LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RD_0RA1LD_0LE0RG_1RC0LC_0RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19847_09 : ~halts (TM_from_str "1RB1LF_0LC1LE_---1RD_1RE0LA_0RF0RC_1LG1RB_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RE_---1LD_1LE0RA_0LF0LC_1RG1LB_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A G [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19847_10 : ~halts (TM_from_str "1RB1LF_0LC1LE_0LA1RD_0RE0LC_1LC0RC_0LD0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RE_0RA1LD_0LE0RC_1RC0LC_0RD0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19847_11 : ~halts (TM_from_str "1RB1LF_0LC1LE_0LA1RD_0RE0LE_1LC0RF_1LG1RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RE_0RA1LD_0LE0RE_1RC0LF_1RG1LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19847_12 : ~halts (TM_from_str "1RB1LF_0LC1LE_0LA1RD_0RE0LG_1LC0RC_0RB1LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RE_0RA1LD_0LE0RG_1RC0LC_0LB1RD_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19847_13 : ~halts (TM_from_str "1RB1LF_0LC1LE_0LA1RD_0RE0LG_1LC0RF_1LG1RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1RE_0RA1LD_0LE0RG_1RC0LF_1RG1LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G F [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19847_14 : ~halts (TM_from_str "1RB1LF_0LC1LE_0LF0LD_0RE0RG_1LB0RA_1RF1RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.
