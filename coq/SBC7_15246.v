(* SBC7_15246.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15246) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15246_00 : ~halts (TM_from_str "1RB1LA_0LC0LE_1LG0RD_1RE0LC_1LF0RA_1LD0LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RE_1RG0LD_1LE0RC_1RF0LA_1RD0RE_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E E C [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_15246_01 : ~halts (TM_from_str "1RB1LA_0LC0LF_1LD1LC_1RE1LB_1LC0RA_1LG0RD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RF_1RD1RC_1LE1RB_1RC0LA_1RG0LD_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_15246_02 : ~halts (TM_from_str "1RB1LA_0LC0LF_1LD1LC_1RE1LB_1LC0RA_1LG0RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RF_1RD1RC_1LE1RB_1RC0LA_1RG0LG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15246_03 : ~halts (TM_from_str "1RB1LA_0LC0LF_1LG0RD_1RE1RB_1LA0RF_0LA1LB_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RF_1RG0LD_1LE1LB_1RA0LF_0RA1RB_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_15246_04 : ~halts (TM_from_str "1RB1LA_0LC0LG_0LE1LD_1LE---_1RF1LB_0RA0LE_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RG_0RE1RD_1RE---_1LF1RB_0LA0RE_0RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_15246_05 : ~halts (TM_from_str "1RB1LA_0LC0LG_1LE1LD_1LE---_1RF1LB_1LC0RA_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RG_1RE1RD_1RE---_1LF1RB_1RC0LA_0LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_15246_06 : ~halts (TM_from_str "1RB1LA_0LC0LG_1LF0LD_0RE---_1LC0RA_1RE1LB_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RG_1RF0RD_0LE---_1RC0LA_1LE1RB_0LB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_15246_07 : ~halts (TM_from_str "1RB1LA_0LC0LG_1RD0RB_1RE0RD_1LF0RC_1RD0LA_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_15246_08 : ~halts (TM_from_str "1RB1LA_0LC0LG_1RF1LD_1LE0LB_0RD1LB_0RA0LE_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RG_1LF1RD_1RE0RB_0LD1RB_0LA0RE_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_15246_09 : ~halts (TM_from_str "1RB1LA_0LC0LG_1RF1LD_1LE0LF_0RD1LB_1LC0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0RG_1LF1RD_1RE0RF_0LD1RB_1RC0LA_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15246_10 : ~halts (TM_from_str "1RB1LA_0LC0RA_1RF0LD_0RE1LB_1LB1RC_0RE0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15246_11 : ~halts (TM_from_str "1RB1LA_0LC0RD_---1LA_1LE1LB_1RF0RF_0LB1RG_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15246_12 : ~halts (TM_from_str "1RB1LA_0LC0RD_0RF1RD_1RE1LF_1RF0RG_0LA---_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15246_13 : ~halts (TM_from_str "1RB1LA_0LC0RD_1RB1RD_1RE1LF_1RF0RG_0LA---_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15246_14 : ~halts (TM_from_str "1RB1LA_0LC0RD_1RD1LA_1RE1LB_0RF0RG_0LA---_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.
