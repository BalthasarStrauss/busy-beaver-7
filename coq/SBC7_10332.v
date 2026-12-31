(* SBC7_10332.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10332) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10332_00 : ~halts (TM_from_str "1RB1LG_1LC---_0LE0RD_0RF0LB_1RF1LC_0RG0LC_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10332_01 : ~halts (TM_from_str "1RB1LG_1LC---_0LE0RD_0RF0LB_1RF1RB_0RG0LC_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10332_02 : ~halts (TM_from_str "1RB1LG_1LC---_0RE0LD_1RC0LA_0LA1RF_0RG1RA_0LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10332_03 : ~halts (TM_from_str "1RB1LG_1LC---_0RE0LD_1RC0LA_1LG1RF_0RG1RA_0LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_10332_04 : ~halts (TM_from_str "1RB1LG_1LC---_0RE1RD_1LA0RC_1LB1LF_0LA0RC_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_0LE1LD_1RA0LC_1RB1RF_0RA0LC_1RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_10332_05 : ~halts (TM_from_str "1RB1LG_1LC---_0RE1RD_1LG0RC_1LB1LF_0LA0LB_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_0LE1LD_1RG0LC_1RB1RF_0RA0RB_1RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_10332_06 : ~halts (TM_from_str "1RB1LG_1LC---_0RE1RD_1LG0RC_1LB1LF_0LA0RC_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_0LE1LD_1RG0LC_1RB1RF_0RA0LC_1RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_10332_07 : ~halts (TM_from_str "1RB1LG_1LC---_0RE1RD_1RA0RC_1LB1LF_0LA0LB_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_0LE1LD_1LA0LC_1RB1RF_0RA0RB_1RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_10332_08 : ~halts (TM_from_str "1RB1LG_1LC---_0RE1RD_1RA0RC_1LB1LF_0LA0RC_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_0LE1LD_1LA0LC_1RB1RF_0RA0LC_1RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_10332_09 : ~halts (TM_from_str "1RB1LG_1LC---_0RE1RD_1RG0RC_1LB1LF_0LA0LB_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_0LE1LD_1LG0LC_1RB1RF_0RA0RB_1RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10332_10 : ~halts (TM_from_str "1RB1LG_1LC---_1LA1LD_1RE0LF_1RC1RD_0LG0RD_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_1RA1RD_1LE0RF_1LC1LD_0RG0LD_1LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101110 d1=110110 d1a=1 *)
Lemma sbc7_10332_11 : ~halts (TM_from_str "1RB1LG_1LC---_1LD0LB_0LE0LA_1RD0RF_1RG1LC_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_1RD0RB_0RE0RA_1LD0LF_1LG1RC_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10332_12 : ~halts (TM_from_str "1RB1LG_1LC---_1LD0LB_1RE1LD_0RA1RF_0LG0RE_0RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_10332_13 : ~halts (TM_from_str "1RB1LG_1LC---_1LF0RD_1RG1RE_0RC1RD_0LA0LC_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10332_14 : ~halts (TM_from_str "1RB1LG_1LC---_1LG1LD_1RE0LF_1RC1RD_0LA0RD_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_1RG1RD_1LE0RF_1LC1LD_0RA0LD_1RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.
