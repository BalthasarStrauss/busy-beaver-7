(* SBC7_14351.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14351) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_14351_00 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LB0LC_1RA1LE_1LF0LG_1LD0RC_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14351_01 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LD---_1RE1RB_0LB1LF_1LA1LF_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LD_1RD---_1LE1LB_0RB1RF_1RA1RF_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14351_02 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LD0RD_0LE1RF_1RB1LC_0LB0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LD_1RD0LD_0RE1LF_1LB1RC_0RB0RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_14351_03 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LD1RE_0LE---_1RG0LF_0RC0LB_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F E F [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=010101 d1=011101 d1a=- *)
Lemma sbc7_14351_04 : ~halts (TM_from_str "1RB0LG_0RC0RD_1RD---_1LE0RA_1LG0LF_1LF0LE_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LD_1LD---_1RE0LA_1RG0RF_1RF0RE_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A E G [0] [1] [1;0] [1] [0;1;0;1;0;1] [0;1;1;1;0;1] [1;0;1;0;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=010101 d1=011101 d1a=- *)
Lemma sbc7_14351_05 : ~halts (TM_from_str "1RB0LG_0RC0RD_1RD---_1LE0RA_1LG1LF_1RF0LE_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LD_1LD---_1RE0LA_1RG1RF_1LF0RE_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A E G [0] [1] [1;0] [1] [0;1;0;1;0;1] [0;1;1;1;0;1] [1;0;1;0;1;0] (@nil Sym) [1;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14351_06 : ~halts (TM_from_str "1RB0LG_0RC0RD_1RD1LF_0RE0LA_1LB1RA_0LC0RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A D [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14351_07 : ~halts (TM_from_str "1RB0LG_0RC0RE_0LD0RA_1LE0LD_1LF1LC_0LA0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LE_0RD0LA_1RE0RD_1RF1RC_0RA0RD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14351_08 : ~halts (TM_from_str "1RB0LG_0RC0RE_0LD0RA_1LE0LD_1LF1LC_0LA0RE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LE_0RD0LA_1RE0RD_1RF1RC_0RA0LE_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14351_09 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0RB_0LE1RA_1LF0LA_0LE---_0LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14351_10 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0RB_0LE1RF_1LD0LA_0LG---_0LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14351_11 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0RB_0LE1RF_1LD0LA_0RB0LA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14351_12 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0RB_0LE1RF_1LD0LA_0RB1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14351_13 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0RB_0LE1RF_1LD0LA_0RB1RB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14351_14 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0RB_0LE1RF_1LD0LA_0RB1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.
