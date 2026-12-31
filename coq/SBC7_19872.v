(* SBC7_19872.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19872) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=110 d1a=- *)
Lemma sbc7_19872_00 : ~halts (TM_from_str "1RB1LF_1LB1RC_0RE0LD_1LC1LA_0RB0RG_1RG---_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E C [0] [0] [0] [0] [1;0;0] [1;1;0] [0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19872_01 : ~halts (TM_from_str "1RB1LF_1LB1RC_1LD0LD_0LA1RE_0RF---_0LG0RD_0RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RB1LC_1RD0RD_0RA1LE_0LF---_0RG0LD_0LC1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_19872_02 : ~halts (TM_from_str "1RB1LF_1LB1RC_1RD1RC_0LE1RG_---1RF_0LA1LG_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A C [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19872_03 : ~halts (TM_from_str "1RB1LF_1LC---_0RE1RD_0LA1RC_1LD1RC_0LG0LB_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC---_0LE1LD_0RA1LC_1RD1LC_0RG0RB_0RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19872_04 : ~halts (TM_from_str "1RB1LF_1LC---_0RE1RD_0LA1RC_1LD1RC_0LG0LB_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC---_0LE1LD_0RA1LC_1RD1LC_0RG0RB_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19872_05 : ~halts (TM_from_str "1RB1LF_1LC---_0RE1RD_0LA1RC_1LD1RC_0LG0LB_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC---_0LE1LD_0RA1LC_1RD1LC_0RG0RB_0LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19872_06 : ~halts (TM_from_str "1RB1LF_1LC---_0RE1RD_0LA1RC_1LD1RC_0LG0LB_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC---_0LE1LD_0RA1LC_1RD1LC_0RG0RB_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19872_07 : ~halts (TM_from_str "1RB1LF_1LC---_0RE1RD_0LA1RC_1LD1RC_0LG0LB_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC---_0LE1LD_0RA1LC_1RD1LC_0RG0RB_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19872_08 : ~halts (TM_from_str "1RB1LF_1LC---_0RE1RD_0LA1RC_1LD1RC_0LG0LB_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC---_0LE1LD_0RA1LC_1RD1LC_0RG0RB_1LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19872_09 : ~halts (TM_from_str "1RB1LF_1LC---_1LA1RD_0LA0RE_1LC1RE_0LA0LG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC---_1RA1LD_0RA0LE_1RC1LE_0RA0RG_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_19872_10 : ~halts (TM_from_str "1RB1LF_1LC---_1RA1RD_1LE0RE_0LF1RE_0LA1RG_0RC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19872_11 : ~halts (TM_from_str "1RB1LF_1LC0LA_1LA0RD_1RG1LE_0LC---_0LD0LB_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RA_1RA0LD_1LG1RE_0RC---_0RD0RB_0LB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G B F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19872_12 : ~halts (TM_from_str "1RB1LF_1LC0LD_0LA1RB_0LA1RE_0RF---_0LG0RD_0RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RD_0RA1LB_0RA1LE_0LF---_0RG0LD_0LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19872_13 : ~halts (TM_from_str "1RB1LF_1LC0LD_0RA0LD_1LE1RC_0RD0LG_0LG---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RD_0LA0RD_1RE1LC_0LD0RG_0RG---_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19872_14 : ~halts (TM_from_str "1RB1LF_1LC0LD_0RA0LD_1LE1RC_0RD0RA_0LG---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RD_0LA0RD_1RE1LC_0LD0LA_0RG---_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
