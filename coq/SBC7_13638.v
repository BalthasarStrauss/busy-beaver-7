(* SBC7_13638.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13638) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_13638_00 : ~halts (TM_from_str "1RB0LD_0RC---_0RD1RB_1LE1RA_0LF0RA_1LG0RB_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13638_01 : ~halts (TM_from_str "1RB0LD_0RC---_0RD1RF_0LE1LB_1RF1LG_0RG0LA_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0LD1LF_0RE1RB_1LF1RG_0LG0RA_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13638_02 : ~halts (TM_from_str "1RB0LD_0RC---_1LB0RD_0LE1RF_1RF1LG_0RG0LA_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RB0LD_0RE1LF_1LF1RG_0LG0RA_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13638_03 : ~halts (TM_from_str "1RB0LD_0RC---_1LC1RD_0RF1LE_0LD1RA_0LA0RG_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13638_04 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0LE_1RC0RG_0LF1LE_1RF1RD_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13638_05 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RF_0LE0LB_0RG1LF_0LA0RF_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LF_0RE0RB_0LG1RF_0RA0LF_1RE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13638_06 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RF_0LE0RA_1RG1LF_0LA1LG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LF_0RE0LA_1LG1RF_0RA1RG_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13638_07 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RF_0LE0RD_1RG1LF_0LA1LG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LF_0RE0LD_1LG1RF_0RA1RG_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13638_08 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RF_0LE1LG_1RE1LF_0LA0RF_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LF_0RE1RG_1LE1RF_0RA0LF_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13638_09 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RF_0LE1RB_1LG1LF_0LA1LB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LF_0RE1LB_1RG1RF_0RA1RB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13638_10 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RF_0LE1RG_0RA1LF_0LA1LG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LF_0RE1LG_0LA1RF_0RA1RG_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13638_11 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RG_0LE0RF_1RC1LF_0LA1LB_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LG_0RE0LF_1LC1RF_0RA1RB_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13638_12 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RG_0LE1LB_0RA1LF_0LA0RD_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LG_0RE1RB_0LA1RF_0RA0LD_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13638_13 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RG_0LE1LB_0RA1LF_0LA0RD_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LG_0RE1RB_0LA1RF_0RA0LD_1RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13638_14 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RG_0LE1RB_1RA1LF_0LA1LE_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LG_0RE1LB_1LA1RF_0RA1RE_0RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
