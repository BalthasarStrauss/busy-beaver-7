(* SBC7_17130.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17130) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17130_00 : ~halts (TM_from_str "1RB1RF_0LC0LF_1RE0RD_0RC---_1LA1RA_0LF1LG_1RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17130_01 : ~halts (TM_from_str "1RB1RF_0LC0LF_1RE0RD_0RC---_1LA1RF_1RB1LG_1RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17130_02 : ~halts (TM_from_str "1RB1RF_0LC0LG_0LA1RD_0RE0LD_1LC1RA_1LC---_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17130_03 : ~halts (TM_from_str "1RB1RF_0LC0LG_0LC1LD_1LE1LG_1RA0RC_0RE0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17130_04 : ~halts (TM_from_str "1RB1RF_0LC0LG_0LF0RD_1LE0RG_1LB---_1RG1RE_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17130_05 : ~halts (TM_from_str "1RB1RF_0LC0LG_0RE1LD_1LE0LB_1RA0RC_0RB0RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17130_06 : ~halts (TM_from_str "1RB1RF_0LC0LG_0RE1LD_1LE0LB_1RA0RC_0RB0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17130_07 : ~halts (TM_from_str "1RB1RF_0LC0LG_0RE1LD_1LE0LB_1RA0RC_0RB0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17130_08 : ~halts (TM_from_str "1RB1RF_0LC0LG_1LA1LD_1LE0LB_1RA0RC_0RE0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_17130_09 : ~halts (TM_from_str "1RB1RF_0LC0LG_1LD1LD_1LE1LB_0RA1LB_---0RG_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1RD1RD_1RE1RB_0LA1RB_---0LG_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17130_10 : ~halts (TM_from_str "1RB1RF_0LC0LG_1LE1LD_1LB0LG_1RF---_1LC0RA_0RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1RE1RD_1RB0RG_1LF---_1RC0LA_0LD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17130_11 : ~halts (TM_from_str "1RB1RF_0LC0LG_1LE1LD_1LE---_1RF1LB_1LC0RA_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1RE1RD_1RE---_1LF1RB_1RC0LA_1RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17130_12 : ~halts (TM_from_str "1RB1RF_0LC0LG_1RC1LD_1LE0RA_0LC1LB_0RA1RE_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1LC1RD_1RE0LA_0RC1RB_0LA1LE_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17130_13 : ~halts (TM_from_str "1RB1RF_0LC0LG_1RE1LD_0LE0RA_0RF0LB_1LB0RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1LE1RD_0RE0LA_0LF0RB_1RB0LB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_17130_14 : ~halts (TM_from_str "1RB1RF_0LC0LG_1RE1LD_1LB0LE_0RA1LC_---1RB_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0RG_1LE1RD_1RB0RE_0LA1RC_---1LB_0RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
