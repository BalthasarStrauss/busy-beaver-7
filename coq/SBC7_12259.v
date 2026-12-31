(* SBC7_12259.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12259) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12259_00 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0LC_0LE1LD_1RF1RB_1RA0RA_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=101101 d1a=- *)
Lemma sbc7_12259_01 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0LD_0LE1LC_1RG1LF_1LC0RA_0RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD0RD_0RE1RC_1LG1RF_1RC0LA_0LF1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12259_02 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0LF_1LE0RA_1LF1RE_0RG1LC_1LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD0RF_1RE0LA_1RF1LE_0LG1RC_1RE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_12259_03 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0RA_0LE0RD_1RB1LF_1LD1RG_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F D A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_12259_04 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0RA_0LE0RD_1RB1LF_1LD1RG_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F D A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_12259_05 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0RA_1LE0LE_0LF1LD_1RG1LC_0RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD0LA_1RE0RE_0RF1RD_1LG1RC_0LC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_12259_06 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0RA_1LE0RC_0LF1LD_1RB0LC_1RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD0LA_1RE0LC_0RF1RD_1LB0RC_1LE0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111001 d1a=111 *)
Lemma sbc7_12259_07 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0RA_1LE0RD_0LA0RF_0LC1LC_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD0LA_1RE0LD_0RA0LF_0RC1RC_0RF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;1] [1;1;1;0;0;1] [0;0;1;0;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12259_08 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0RD_0LE1LB_1RB1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD0LD_0RE1RB_1LB1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12259_09 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0RD_0LE1LB_1RG1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD0LD_0RE1RB_1LG1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12259_10 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1LE_1RE1RG_1RF0LC_1RA1LF_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12259_11 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RE_0LE0RA_0RF1LD_0LA0RB_0LG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12259_12 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RE_0LE0RA_1RF0LF_0RC1LD_0LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12259_13 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RE_0LE1RA_0RF1LD_0LA0RB_0LG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12259_14 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RE_0LE1RG_0RF1LD_0LA0RB_0LE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
