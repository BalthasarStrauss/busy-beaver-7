(* SBC7_4406.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4406) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_4406_00 : ~halts (TM_from_str "1RB0LG_1LC---_1RE0LD_1LE0LG_1LC0RF_0RA1RC_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC---_1LE0RD_1RE0RG_1RC0LF_0LA1LC_1LE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_4406_01 : ~halts (TM_from_str "1RB0LG_1LC---_1RE0LD_1LE0LG_1LC0RF_0RA1RC_1RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC---_1LE0RD_1RE0RG_1RC0LF_0LA1LC_1LE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_4406_02 : ~halts (TM_from_str "1RB0LG_1LC---_1RE0LD_1LE0LG_1LC0RF_0RA1RC_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC---_1LE0RD_1RE0RG_1RC0LF_0LA1LC_1LE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_4406_03 : ~halts (TM_from_str "1RB0LG_1LC---_1RE0LD_1LE0LG_1LC0RF_0RA1RG_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC---_1LE0RD_1RE0RG_1RC0LF_0LA1LG_1LE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_4406_04 : ~halts (TM_from_str "1RB0LG_1LC---_1RE0LD_1LE0LG_1LC0RF_0RA1RG_1RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC---_1LE0RD_1RE0RG_1RC0LF_0LA1LG_1LE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4406_05 : ~halts (TM_from_str "1RB0LG_1LC---_1RF0LD_1LE0RC_1LC1RA_1LG0RF_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC---_1LF0RD_1RE0LC_1RC1LA_1RG0LF_1LC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_4406_06 : ~halts (TM_from_str "1RB0LG_1LC---_1RF0LD_1LE1LC_0RF0RA_1RG1RF_1LC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4406_07 : ~halts (TM_from_str "1RB0LG_1LC---_1RG0LD_1RE0LA_0RF0RE_1RC1RD_1RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4406_08 : ~halts (TM_from_str "1RB0LG_1LC---_1RG0LD_1RE0LA_0RF0RE_1RC1RD_1RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4406_09 : ~halts (TM_from_str "1RB0LG_1LC---_1RG1RD_1LF1RE_0RF1RA_0LC0RG_0RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4406_10 : ~halts (TM_from_str "1RB0LG_1LC0LA_0LD0LB_1RE0RD_0RF0RE_1LG1RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RA_0RD0RB_1LE0LD_0LF0LE_1RG1LD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4406_11 : ~halts (TM_from_str "1RB0LG_1LC0LA_0LD0LB_1RE1LD_1RF0LF_1LB0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RA_0RD0RB_1LE1RD_1LF0RF_1RB0LD_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4406_12 : ~halts (TM_from_str "1RB0LG_1LC0LA_0LD0LB_1RE1LD_1RF0LF_1LB0RD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RA_0RD0RB_1LE1RD_1LF0RF_1RB0LD_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_4406_13 : ~halts (TM_from_str "1RB0LG_1LC0LA_0LD0LD_1RE1LF_0RF1RD_1LB0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RA_0RD0RD_1LE1RF_0LF1LD_1RB0LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4406_14 : ~halts (TM_from_str "1RB0LG_1LC0LA_0LF1LD_0RE---_1LG0RC_1RD1LE_0LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RA_0RF1RD_0LE---_1RG0LC_1LD1RE_0RF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
