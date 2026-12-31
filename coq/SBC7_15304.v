(* SBC7_15304.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15304) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15304_00 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RG1LD_1LE---_1RB0LF_1LE1LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LG1RD_1RE---_1LB0RF_1RE1RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15304_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RG1LD_1LE1LF_0RA0LD_0LB0RE_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LG1RD_1RE1RF_0LA0RD_0RB0LE_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15304_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RG1LD_1LE1LF_1RB0LD_0LB0RE_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LG1RD_1RE1RF_1LB0RD_0RB0LE_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15304_03 : ~halts (TM_from_str "1RB1LA_1LC0RB_1RE0LD_1LE1RG_0RA0LF_1LD0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LB_1LE0RD_1RE1LG_0LA0RF_1RD0LA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_15304_04 : ~halts (TM_from_str "1RB1LA_1LC0RB_1RG1LD_0LE0RG_1LF---_1LG1RC_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LB_1LG1RD_0RE0LG_1RF---_1RG1LC_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_15304_05 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE---_0LF0LF_0LG0RD_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE---_0RF0RF_0RG0LD_1RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C F [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_15304_06 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE---_1LF0LG_0RE0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE---_1RF0RG_0LE0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C F [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_15304_07 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE---_1LF0LG_0RE1RE_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE---_1RF0RG_0LE1LE_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C F [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=- *)
Lemma sbc7_15304_08 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE---_1RF0LG_1LF0RE_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE---_1LF0RG_1RF0LE_0RB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G D [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_15304_09 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA1LD_1RE---_1LG0LF_0LB1LE_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA1RD_1LE---_1RG0RF_0RB1RE_0LE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C G [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=010100 d1a=- *)
Lemma sbc7_15304_10 : ~halts (TM_from_str "1RB1LA_1LC0RD_0LE0RB_1RE0RF_0LF0RG_1RA0LB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_0RE0LB_1LE0LF_0RF0LG_1LA0RB_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [1] [0] [1;0;0] [0] [0;1;1;1;0;0] [0;1;0;1;0;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15304_11 : ~halts (TM_from_str "1RB1LA_1LC0RD_0LE0RD_0RA1LC_0LF0RD_1LD0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_0RE0LD_0LA1RC_0RF0LD_1RD0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15304_12 : ~halts (TM_from_str "1RB1LA_1LC0RD_0LE1LD_1LE0LG_1LF0RF_0RA0LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_0RE1RD_1RE0RG_1RF0LF_0LA0RD_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15304_13 : ~halts (TM_from_str "1RB1LA_1LC0RD_0LF0RD_0RA1LE_0LC0LC_1LD0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_0RF0LD_0LA1RE_0RC0RC_1RD0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15304_14 : ~halts (TM_from_str "1RB1LA_1LC0RD_0LF0RD_0RA1LE_0LC0LD_1LD0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_0RF0LD_0LA1RE_0RC0RD_1RD0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F C [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.
