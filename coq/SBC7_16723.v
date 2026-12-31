(* SBC7_16723.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16723) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16723_00 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD1RF_0LA0RE_0RB1LE_1RG---_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16723_01 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD1RF_0LE0RB_1RB1RC_0RD1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16723_02 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD1RG_0LE0RB_0RF1RF_0LA---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16723_03 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD1RG_0RE0RB_0LF1LF_0LA---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16723_04 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD1RG_0RE0RB_1RA1LF_0LA0RD_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16723_05 : ~halts (TM_from_str "1RB1RC_0RC0LD_0LD1RG_0RE0LB_1LF---_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16723_06 : ~halts (TM_from_str "1RB1RC_0RC0LD_0RD---_1LE1RF_0LF0RB_1RG1RD_0LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16723_07 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD0LF_0LA0RE_0RB0LC_0RG---_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16723_08 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD0LF_0LA0RE_0RF0LC_0RG---_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16723_09 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD0RF_0LE---_1RG1LF_0LB1RG_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RD_1RD0LF_0RE---_1LG1RF_0RB1LG_1RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16723_10 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD1LE_0LA0RE_0RG0LF_1LD---_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16723_11 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD1LE_0LA0RE_1RB0LF_1LG---_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RD_1RD1RE_0RA0LE_1LB0RF_1RG---_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16723_12 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD1LE_0LA0RE_1RB0LF_1LG---_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RD_1RD1RE_0RA0LE_1LB0RF_1RG---_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16723_13 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD1LF_0LA0RE_0LF0LC_0RG---_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16723_14 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD1LF_0LA0RE_0RB0LC_0RG---_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
