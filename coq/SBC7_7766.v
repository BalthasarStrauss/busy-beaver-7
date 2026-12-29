(* SBC7_7766.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7766) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7766_00 : ~halts (TM_from_str "1RB1LC_1LC---_1RA1RD_0RF0LE_1RG1LF_0LE0RG_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7766_01 : ~halts (TM_from_str "1RB1LC_1LC---_1RA1RD_0RF0LE_1RG1LF_0LE0RG_0RC1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_7766_02 : ~halts (TM_from_str "1RB1LC_1LC---_1RD0RA_1LC0LE_0RG1LF_1RG0LD_1RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7766_03 : ~halts (TM_from_str "1RB1LC_1LC---_1RD0RA_1LE0RC_0RB0LF_1LG0RA_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC---_1LD0LA_1RE0LC_0LB0RF_1RG0LA_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7766_04 : ~halts (TM_from_str "1RB1LC_1LC---_1RD0RA_1LE0RC_0RB0LF_1LG1LB_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC---_1LD0LA_1RE0LC_0LB0RF_1RG1RB_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_7766_05 : ~halts (TM_from_str "1RB1LC_1LC---_1RD0RA_1LE0RC_0RB0LF_1LG1LB_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC---_1LD0LA_1RE0LC_0LB0RF_1RG1RB_0RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7766_06 : ~halts (TM_from_str "1RB1LC_1LC---_1RD0RA_1LE0RC_1RB0LF_1LG1LB_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC---_1LD0LA_1RE0LC_1LB0RF_1RG1RB_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_7766_07 : ~halts (TM_from_str "1RB1LC_1LC---_1RD0RA_1LE0RC_1RB0LF_1LG1LB_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC---_1LD0LA_1RE0LC_1LB0RF_1RG1RB_0RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7766_08 : ~halts (TM_from_str "1RB1LC_1LC---_1RE0LD_0RE0RB_0LB0RF_1RG0LB_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7766_09 : ~halts (TM_from_str "1RB1LC_1LC---_1RE0LD_0RE1RF_1LF1RE_1RG0RD_1RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7766_10 : ~halts (TM_from_str "1RB1LC_1LC---_1RE0LD_0RE1RF_1LF1RE_1RG0RD_1RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7766_11 : ~halts (TM_from_str "1RB1LC_1LC---_1RE0LD_1RE0LE_0LA0RF_1RG1RA_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_7766_12 : ~halts (TM_from_str "1RB1LC_1LC---_1RF0LD_1LE1RG_1LC0LB_0LA0RD_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC---_1LF0RD_1RE1LG_1RC0RB_0RA0LD_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7766_13 : ~halts (TM_from_str "1RB1LC_1LC---_1RG0LD_0LE0RC_1RF0LB_1LA0LD_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC---_1LG0RD_0RE0LC_1LF0RB_1RA0RD_1RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7766_14 : ~halts (TM_from_str "1RB1LC_1LC---_1RG0LD_1LE1RE_0RF1RA_0RG0LB_1RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
