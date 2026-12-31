(* SBC7_18745.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18745) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18745_00 : ~halts (TM_from_str "1RB0LG_0LC---_1RE0LD_1LC0LD_1RF0RF_1RG1LG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18745_01 : ~halts (TM_from_str "1RB0LG_0LC---_1RE0LD_1LC0RB_1LC1RF_1RG1RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18745_02 : ~halts (TM_from_str "1RB0LG_0LC---_1RE0LD_1LC1RD_0LD1RF_1RG1RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18745_03 : ~halts (TM_from_str "1RB0LG_0LC---_1RE0LD_1LC1RD_0LF1RF_1RG1RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18745_04 : ~halts (TM_from_str "1RB0LG_0LC---_1RE0LD_1LC1RD_0RA1RF_1RG1RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18745_05 : ~halts (TM_from_str "1RB0LG_0LC---_1RE0LD_1LC1RD_1LC1RF_1RG1RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18745_06 : ~halts (TM_from_str "1RB0LG_0LC---_1RE0LD_1LC1RD_1RB1RF_1RG1RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18745_07 : ~halts (TM_from_str "1RB0LG_0LC---_1RE0LD_1LC1RE_1LC1RF_1RG1RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18745_08 : ~halts (TM_from_str "1RB0LG_0LC---_1RG0LD_0RE1RF_1LF1RE_0RA0RD_1LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18745_09 : ~halts (TM_from_str "1RB0LG_0LC0LA_1RE0LD_0RE0RA_0LF0RG_1LC0RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18745_10 : ~halts (TM_from_str "1RB0LG_0LC0LC_0LA1RD_0RE---_1RF0RA_1LA0LC_1LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0RC_0RA1LD_0LE---_1LF0LA_1RA0RC_1RF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=010110 d1=011010 d1a=- *)
Lemma sbc7_18745_11 : ~halts (TM_from_str "1RB0LG_0LC0LC_1RG0RD_1RE---_1RF1RG_0RC0RE_1LA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C D E [0] [0] [0;0;1] [0] [0;1;0;1;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18745_12 : ~halts (TM_from_str "1RB0LG_0LC0LE_0RC0LD_1LA---_1RF0RE_1LA0RG_1RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18745_13 : ~halts (TM_from_str "1RB0LG_0LC0LE_0RC0LD_1LA0RG_1RD0RF_1RD---_1RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_18745_14 : ~halts (TM_from_str "1RB0LG_0LC0LE_1LE0RD_0RC---_0RF0LF_1RA1RG_1LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G G C [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.
