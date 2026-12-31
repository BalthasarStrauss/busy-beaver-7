(* SBC7_16506.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16506) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_16506_00 : ~halts (TM_from_str "1RB1LG_0RC---_1RD1RC_0LE1LA_1RB0LF_1LG0RE_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1LD1LC_0RE1RA_1LB0RF_1RG0LE_0RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16506_01 : ~halts (TM_from_str "1RB1LG_0RC---_1RD1RD_0RE0LF_1LF0LB_0LA0RA_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1LD1LD_0LE0RF_1RF0RB_0RA0LA_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16506_02 : ~halts (TM_from_str "1RB1LG_0RC---_1RD1RE_1RE1RG_0RF0LA_1LG0RB_0LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16506_03 : ~halts (TM_from_str "1RB1LG_0RC---_1RD1RE_1RE1RG_0RF0LD_1LG0RB_0LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16506_04 : ~halts (TM_from_str "1RB1LG_0RC0LA_1LD0RD_0LE1RB_1RF1LC_0LD0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RA_1RD0LD_0RE1LB_1LF1RC_0RD0RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16506_05 : ~halts (TM_from_str "1RB1LG_0RC0LA_1LD0RD_0LE1RB_1RF1LC_0LD0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RA_1RD0LD_0RE1LB_1LF1RC_0RD0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_16506_06 : ~halts (TM_from_str "1RB1LG_0RC0LA_1RD0RB_1LE1RA_1RG1LF_0RD---_0LB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B A [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_16506_07 : ~halts (TM_from_str "1RB1LG_0RC0LB_0LC1RD_0RE---_1LE1RF_0RG0LA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_16506_08 : ~halts (TM_from_str "1RB1LG_0RC0LB_0LD0RG_1LE1LF_0RD1RB_0LA---_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RB_0RD0LG_1RE1RF_0LD1LB_0RA---_1RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E D [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=001010 d1=101010 d1a=101 *)
Lemma sbc7_16506_09 : ~halts (TM_from_str "1RB1LG_0RC0LB_1LD0LB_0LE0LF_1RF1LC_1RA---_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RB_1RD0RB_0RE0RF_1LF1RC_1LA---_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B D [1] [0] [1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16506_10 : ~halts (TM_from_str "1RB1LG_0RC0LB_1LD0RG_1LE---_1RF1RB_0RB0RA_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E C E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16506_11 : ~halts (TM_from_str "1RB1LG_0RC0LB_1LD0RG_1LE---_1RF1RB_0RD0RA_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16506_12 : ~halts (TM_from_str "1RB1LG_0RC0LB_1LD0RG_1LE---_1RF1RB_0RD0RA_0RE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16506_13 : ~halts (TM_from_str "1RB1LG_0RC0LB_1LD0RG_1LE---_1RF1RB_0RD0RA_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E C E [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_16506_14 : ~halts (TM_from_str "1RB1LG_0RC0LB_1RD0RE_1LE1RA_0RC0LF_0LA---_1LD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.
