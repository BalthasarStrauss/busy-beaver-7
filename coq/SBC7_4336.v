(* SBC7_4336.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4336) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4336_00 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RA_1LE0RC_1LF0LE_0LA0LF_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LA_1RE0LC_1RF0RE_0RA0RF_1RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4336_01 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RA_1LE0RC_1LF0LE_0LA0LF_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LA_1RE0LC_1RF0RE_0RA0RF_1RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_4336_02 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RB_1LE1RA_0LC0LF_0LA0LG_0RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_4336_03 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RB_1LE1RA_0LC0LF_0LA1LD_0RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_4336_04 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RB_1LE1RA_0LC0LF_0LA1RF_0RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111000 d1=111010 d1a=11101 *)
Lemma sbc7_4336_05 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RB_1LE1RA_0LD0LF_0LA0LG_1RG0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1;1;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_4336_06 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RB_1LE1RA_0LD0LF_0LA1LD_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111000 d1=111010 d1a=11101 *)
Lemma sbc7_4336_07 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RB_1LE1RA_0LD0LF_0LA1LD_1RG0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1;1;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_4336_08 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RB_1LE1RA_0LD0LF_0LA1RF_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_4336_09 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RB_1LE1RA_0LF0RF_0LA0LG_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_4336_10 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RB_1LE1RA_0LF0RF_0LA1RF_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_4336_11 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RB_1LE1RA_0RC0LF_0LA0LE_1RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_4336_12 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RB_1LE1RA_0RG0LF_0LA0LE_1RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_4336_13 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RB_1LE1RE_1RF0LD_0LC0LA_1RE0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4336_14 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RC_0RE0LF_1LF0RC_0LA0LE_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LC_0LE0RF_1RF0LC_0RA0RE_1RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.
