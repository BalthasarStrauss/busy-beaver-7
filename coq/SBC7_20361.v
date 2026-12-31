(* SBC7_20361.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20361) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011100 d1=011101 d1a=01 *)
Lemma sbc7_20361_00 : ~halts (TM_from_str "1RB1RG_0RC0LA_1LD0RA_0LE---_1LF0LD_1RG1LC_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RA_1RD0LA_0RE---_1RF0RD_1LG1RC_1RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] [0;1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20361_01 : ~halts (TM_from_str "1RB1RG_0RC0LA_1LD0RA_1LE---_0LF0LB_1RB0LC_1RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RA_1RD0LA_1RE---_0RF0RB_1LB0RC_1LE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [1;0;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20361_02 : ~halts (TM_from_str "1RB1RG_0RC0LA_1LD0RD_0LE0LF_1RB1LC_0RA---_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RA_1RD0LD_0RE0RF_1LB1RC_0LA---_0RG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20361_03 : ~halts (TM_from_str "1RB1RG_0RC0LA_1LD0RD_0LE0LF_1RB1LC_0RE---_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RA_1RD0LD_0RE0RF_1LB1RC_0LE---_0RG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_20361_04 : ~halts (TM_from_str "1RB1RG_0RC0LA_1RD0LE_1LC0RG_0LF---_1LD1LB_1RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RA_1LD0RE_1RC0LG_0RF---_1RD1RB_1LB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B A [1] [1] [0] [1] [0;0;0;0] [0;0;1;0] [0;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20361_05 : ~halts (TM_from_str "1RB1RG_0RC0LB_0LD1RD_1LE0RA_1RA1LF_1LB0LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_0RD1LD_1RE0LA_1LA1RF_1RB0RA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20361_06 : ~halts (TM_from_str "1RB1RG_0RC0LB_0LD1RD_1LE0RA_1RF1LF_1LB0LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_0RD1LD_1RE0LA_1LF1RF_1RB0RA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20361_07 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LB0LD_1LE0LD_1RF1LC_1RA0RF_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20361_08 : ~halts (TM_from_str "1RB1RG_0RC0LB_1RD---_1LE0LG_1RF0LD_1RA0RF_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20361_09 : ~halts (TM_from_str "1RB1RG_0RC0LB_1RD---_1LE0LG_1RF0LD_1RA0RF_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20361_10 : ~halts (TM_from_str "1RB1RG_0RC0LB_1RD---_1LE0LG_1RF0LD_1RA0RF_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20361_11 : ~halts (TM_from_str "1RB1RG_0RC0LC_0LD0LD_1LE0LD_1RF1LC_1RA0RF_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=1 qL=0 qR=1 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_20361_12 : ~halts (TM_from_str "1RB1RG_0RC0LC_0RD0RA_1LE0RE_1LF0LE_0LA1RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 1%nat E B E [0] [1] [0;0;1] [1] [0;0;0;1;0;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20361_13 : ~halts (TM_from_str "1RB1RG_0RC0LD_0LD0LD_1LE0LD_1RF1LC_1RA0RF_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20361_14 : ~halts (TM_from_str "1RB1RG_0RC0LD_0LD0RF_0LE1LD_1RE1RC_---0RA_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
