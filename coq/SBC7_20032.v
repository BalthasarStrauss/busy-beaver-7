(* SBC7_20032.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20032) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=010010 d1a=- *)
Lemma sbc7_20032_00 : ~halts (TM_from_str "1RB1RB_0LB1RC_0RD---_0LE0RA_1LF0LC_0LG0LE_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RB1LC_0LD---_0RE0LA_1RF0RC_0RG0RE_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=010010 d1a=- *)
Lemma sbc7_20032_01 : ~halts (TM_from_str "1RB1RB_0LB1RC_0RD---_0LE0RA_1LF0RG_0LG1LE_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RB1LC_0LD---_0RE0LA_1RF0LG_0RG1RE_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=011010 d1a=- *)
Lemma sbc7_20032_02 : ~halts (TM_from_str "1RB1RB_0LB1RC_0RD---_0LE0RA_1LF1LE_0LG0LE_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RB1LC_0LD---_0RE0LA_1RF1RE_0RG0RE_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [0;1;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=010010 d1a=- *)
Lemma sbc7_20032_03 : ~halts (TM_from_str "1RB1RB_0LB1RC_0RD0LC_0LE0RA_1LF---_0LG0LC_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RB1LC_0LD0RC_0RE0LA_1RF---_0RG0RC_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=011010 d1a=- *)
Lemma sbc7_20032_04 : ~halts (TM_from_str "1RB1RB_0LB1RC_0RD1LE_0LE0RA_1LF---_0LG0LC_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RB1LC_0LD1RE_0RE0LA_1RF---_0RG0RC_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [0;1;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20032_05 : ~halts (TM_from_str "1RB1RB_0LC---_0LD0RD_0RE1LF_1LF1RG_0LG0RA_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20032_06 : ~halts (TM_from_str "1RB1RB_0LC---_1LD0LC_1RE0LC_1RF0RF_1RG1LG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20032_07 : ~halts (TM_from_str "1RB1RB_0LC---_1LF0RD_0RE0RB_1LF1RG_0LG0RA_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20032_08 : ~halts (TM_from_str "1RB1RB_0LC---_1RD1LC_1RF0RE_1RF1LB_1RA0RG_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20032_09 : ~halts (TM_from_str "1RB1RB_0LC---_1RD1LC_1RG0RE_0LF1LB_0RD0LA_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20032_10 : ~halts (TM_from_str "1RB1RB_0LC---_1RE0LD_1LC0LD_1RF0RF_1RG1LG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20032_11 : ~halts (TM_from_str "1RB1RB_0LC0LF_1LE0RD_1RC1LD_1RA1LF_1LB1LG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0RF_1RE0LD_1LC1RD_1LA1RF_1RB1RG_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20032_12 : ~halts (TM_from_str "1RB1RB_0LC0RA_1LF0RD_0RE---_1RC0LB_0LG1LD_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20032_13 : ~halts (TM_from_str "1RB1RB_0LC0RA_1LF0RD_0RE---_1RC0LD_0LG0LB_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20032_14 : ~halts (TM_from_str "1RB1RB_0LC0RA_1LF0RD_0RE---_1RC1RC_0LG0LB_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
