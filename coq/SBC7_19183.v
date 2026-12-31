(* SBC7_19183.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19183) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19183_00 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RB1RD_1LE0LB_1RB0LD_1RA0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19183_01 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RB1RD_1LE1LE_1LC0LE_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19183_02 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RB1RD_1LE1LF_1LC0LE_1RA0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19183_03 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RD1LB_0RE0LG_1LB1RC_0RD0LE_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19183_04 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RD1LB_0RE1LA_1LB1RC_---0LE_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19183_05 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RD1LB_0RE1LA_1LB1RC_---0LG_1LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19183_06 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RD1LB_0RE1LG_1LB1RC_---0LE_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19183_07 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RD1RD_1LE0LB_1RB0LD_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19183_08 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RD1RD_1LE0LB_1RB0LD_1RA0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19183_09 : ~halts (TM_from_str "1RB0RG_0LC0RG_0RA0LD_1LE---_1LF0LB_1LC0RG_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LG_0LA0RD_1RE---_1RF0RB_1RC0LG_1LF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19183_10 : ~halts (TM_from_str "1RB0RG_0LC0RG_0RA0LD_1LE---_1LF0LB_1LC0RG_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LG_0LA0RD_1RE---_1RF0RB_1RC0LG_1LF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_19183_11 : ~halts (TM_from_str "1RB0RG_0LC0RG_1LD1LC_0LE0LA_1LF1RA_0RE---_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LG_1RD1RC_0RE0RA_1RF1LA_0LE---_1RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A C [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_19183_12 : ~halts (TM_from_str "1RB0RG_0LC0RG_1RF0LD_1LE1LF_1LC0LB_1LC0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LG_1LF0RD_1RE1RF_1RC0RB_1RC0LA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_19183_13 : ~halts (TM_from_str "1RB0RG_0LC0RG_1RF1LD_1LE1LF_1LC0LB_1LC0RA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LG_1LF1RD_1RE1RF_1RC0RB_1RC0LA_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19183_14 : ~halts (TM_from_str "1RB0RG_0LC1LA_0LE0RD_1LC0RA_1RF0LF_1RB1LC_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
