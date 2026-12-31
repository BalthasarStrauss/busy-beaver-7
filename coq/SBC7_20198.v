(* SBC7_20198.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20198) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_20198_00 : ~halts (TM_from_str "1RB1RE_0LC---_0LG1LD_1RA0RF_1RD0LB_1RG1RG_1LE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_20198_01 : ~halts (TM_from_str "1RB1RE_0LC---_0LG1LD_1RA0RF_1RD0LB_1RG1RG_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_20198_02 : ~halts (TM_from_str "1RB1RE_0LC---_0RA1LD_1RA0LG_0RF0RC_1RD0RA_1LC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A F [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20198_03 : ~halts (TM_from_str "1RB1RE_0LC---_1LD0LD_1LE1LC_1LF0RA_0LG1RF_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_1RD0RD_1RE1RC_1RF0LA_0RG1LF_1LD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20198_04 : ~halts (TM_from_str "1RB1RE_0LC---_1LD0LD_1LE1LC_1LF0RA_1LG1RF_0RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_1RD0RD_1RE1RC_1RF0LA_1RG1LF_0LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20198_05 : ~halts (TM_from_str "1RB1RE_0LC---_1LD1RC_1RA0LC_1RF0RG_0RD0RE_0LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20198_06 : ~halts (TM_from_str "1RB1RE_0LC---_1LD1RC_1RA0LC_1RF1RG_0LE0RE_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20198_07 : ~halts (TM_from_str "1RB1RE_0LC---_1LD1RC_1RA0LC_1RF1RG_0RD0RE_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_20198_08 : ~halts (TM_from_str "1RB1RE_0LC---_1LD1RD_0LE0LE_1RF1LC_0RG0RF_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_20198_09 : ~halts (TM_from_str "1RB1RE_0LC---_1LD1RD_0LE0LE_1RF1LC_1RG0RF_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20198_10 : ~halts (TM_from_str "1RB1RE_0LC---_1LE1LD_1LC0LC_1LF0RA_0LG1RF_1RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_1RE1RD_1RC0RC_1RF0LA_0RG1LF_1LC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20198_11 : ~halts (TM_from_str "1RB1RE_0LC---_1LE1RD_1LE1LF_1RF0LD_0LC0RG_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20198_12 : ~halts (TM_from_str "1RB1RE_0LC---_1LG1LD_0RA0RD_0RF0RG_0LC0LC_1RD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G D G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_20198_13 : ~halts (TM_from_str "1RB1RE_0LC---_1LG1LD_1RA0RF_1RD0LB_1LC1RG_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20198_14 : ~halts (TM_from_str "1RB1RE_0LC---_1RA0LD_1LC1RD_1LA1RF_0RC0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
