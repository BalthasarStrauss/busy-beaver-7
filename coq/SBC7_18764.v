(* SBC7_18764.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18764) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18764_00 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LD1LF_0LE1RB_1RB1LC_0RF0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_1RD1RF_0RE1LB_1LB1RC_0LF0LD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18764_01 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LD1LF_0LE1RB_1RB1LC_0RG---_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_1RD1RF_0RE1LB_1LB1RC_0LG---_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18764_02 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LD1LG_0LE1RB_1RF1LC_0LD0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RA_1RD1RG_0RE1LB_1LF1RC_0RD0LD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18764_03 : ~halts (TM_from_str "1RB0LG_0RC0LB_0RD0RB_1LE1RA_0LF---_0LA0RA_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18764_04 : ~halts (TM_from_str "1RB0LG_0RC0LC_0RD0RB_1LE1RA_0LF---_0LA0LB_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_18764_05 : ~halts (TM_from_str "1RB0LG_0RC0LC_1RD0RG_0LE0RF_1RG1LF_0LD0RA_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A G [1] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18764_06 : ~halts (TM_from_str "1RB0LG_0RC0LD_0LD0RG_1RE0LE_0RF1LC_1LC1RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18764_07 : ~halts (TM_from_str "1RB0LG_0RC0LD_0RD0RB_1LE1RA_0LF---_0LA1LC_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18764_08 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1RA_1RE0RE_0RB1LF_---0LA_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18764_09 : ~halts (TM_from_str "1RB0LG_0RC0LD_1LD1RA_1RE0RF_---1LF_0RB0LA_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_18764_10 : ~halts (TM_from_str "1RB0LG_0RC0LD_1RD0RB_1LE1RA_---0LF_0LA1LC_1RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18764_11 : ~halts (TM_from_str "1RB0LG_0RC0LD_1RD0RB_1LE1RA_---0LF_0LA1LC_1RG1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18764_12 : ~halts (TM_from_str "1RB0LG_0RC0LD_1RD1RG_1LE0RB_0LA1LF_1RA---_0RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18764_13 : ~halts (TM_from_str "1RB0LG_0RC0LE_0LD0RB_1RE0LA_0RF---_1LC1RA_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18764_14 : ~halts (TM_from_str "1RB0LG_0RC0LE_0LD0RG_1RE0LE_0RF1LC_1LC1RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
