(* SBC7_17656.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17656) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17656_00 : ~halts (TM_from_str "1RB0LD_1LC1LA_0LD0LC_1RE0LB_0RF---_1RG0RD_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RA_0RD0RC_1LE0RB_0LF---_1LG0LD_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17656_01 : ~halts (TM_from_str "1RB0LD_1LC1LA_1LE1RA_0LF0RC_0RF0LG_1RC0LE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RA_1RE1LA_0RF0LC_0LF0RG_1LC0RE_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C G D [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17656_02 : ~halts (TM_from_str "1RB0LD_1LC1LA_1LF1RA_0LE0RE_1RC0LF_0RE0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RA_1RF1LA_0RE0LE_1LC0RF_0LE0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C G D [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17656_03 : ~halts (TM_from_str "1RB0LD_1LC1LA_1LF1RD_0RG0LE_0LB0RF_1RD---_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RA_1RF1LD_0LG0RE_0RB0LF_1LD---_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17656_04 : ~halts (TM_from_str "1RB0LD_1LC1LD_0RD1RB_0LF1RE_1LF0RE_0RB1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RD_0LD1LB_0RF1LE_1RF0LE_0LB1RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17656_05 : ~halts (TM_from_str "1RB0LD_1LC1RB_1LE1RD_0RB0RB_1LD1LF_0LA0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LB_1RE1LD_0LB0LB_1RD1RF_0RA0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17656_06 : ~halts (TM_from_str "1RB0LD_1LC1RC_0LE1RA_0LF0RB_1LA0RA_0LG0LE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LC_0RE1LA_0RF0LB_1RA0LA_0RG0RE_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17656_07 : ~halts (TM_from_str "1RB0LD_1LC1RD_0LE1RD_0RB0RC_1LD1LF_1LG---_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LD_0RE1LD_0LB0LC_1RD1RF_1RG---_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=110 d1=010 d1a=- *)
Lemma sbc7_17656_08 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LF0RA_1LE1LC_1LB1LD_1RA0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_0RF0LA_1RE1RC_1RB1RD_1LA0RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A C D [1] [1] [1] [1] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17656_09 : ~halts (TM_from_str "1RB0LD_1LC1RG_1LD0LC_0LE1LG_1RF0RE_1RG---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LG_1RD0RC_0RE1RG_1LF0LE_1LG---_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17656_10 : ~halts (TM_from_str "1RB0LD_1RC---_1LA0RE_1LF1LB_1RC1LE_0RC0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RA0LE_1RF1RB_1LC1RE_0LC0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17656_11 : ~halts (TM_from_str "1RB0LD_1RC---_1LA1RE_1LF1LB_0LE0RB_0RC0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RA1LE_1RF1RB_0RE0LB_0LC0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17656_12 : ~halts (TM_from_str "1RB0LD_1RC---_1LA1RE_1LF1LB_0LE0RB_0RE0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RA1LE_1RF1RB_0RE0LB_0LE0RG_0RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17656_13 : ~halts (TM_from_str "1RB0LD_1RC---_1LC1RD_0LF1LE_1RF0LF_0RA1LG_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RC1LD_0RF1RE_1LF0RF_0LA1RG_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17656_14 : ~halts (TM_from_str "1RB0LD_1RC0LC_1LA0RD_0LA1LE_1LF1LG_1LD0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RC_1RA0LD_0RA1RE_1RF1RG_1RD0RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;1;0] 15000%N. Qed.
