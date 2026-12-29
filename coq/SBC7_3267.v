(* SBC7_3267.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3267) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3267_00 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RG_0LA0RB_1RF0LB_1LD---_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3267_01 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RG_0LA0RB_1RF0LE_1LD---_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3267_02 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RG_0LA0RB_1RF1LD_1LD---_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3267_03 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RG_0LA0RB_1RF1LD_1LG---_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3267_04 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RG_0LA0RB_1RF1RD_1LD---_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3267_05 : ~halts (TM_from_str "1RB0LE_0RC0LB_1LD1RG_0LA0RB_1RF1RE_1LD---_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3267_06 : ~halts (TM_from_str "1RB0LE_0RC0LB_1RD---_0LE0LB_1RF1LD_0RG0RF_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=001 *)
Lemma sbc7_3267_07 : ~halts (TM_from_str "1RB0LE_0RC0LB_1RD0LD_1LA0RB_0LF---_1LG1LC_1RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RB_1LD0RD_1RA0LB_0RF---_1RG1RC_1LD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=001 *)
Lemma sbc7_3267_08 : ~halts (TM_from_str "1RB0LE_0RC0LB_1RD0LD_1LA0RB_0LF---_1LG1LG_1RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RB_1LD0RD_1RA0LB_0RF---_1RG1RG_1LD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100101 d1=100100 d1a=1001 *)
Lemma sbc7_3267_09 : ~halts (TM_from_str "1RB0LE_0RC0LB_1RD0LD_1LA0RB_0LF---_1RE1LG_1RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0RB_1LD0RD_1RA0LB_0RF---_1LE1RG_1LD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D G B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_3267_10 : ~halts (TM_from_str "1RB0LE_0RC0LB_1RD0LF_1LA1RB_1LC---_0LG0RB_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111110 d1a=1111 *)
Lemma sbc7_3267_11 : ~halts (TM_from_str "1RB0LE_0RC0LB_1RD0LG_1RE0RA_1RF0LG_0LC---_1RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111110 d1a=1111 *)
Lemma sbc7_3267_12 : ~halts (TM_from_str "1RB0LE_0RC0LB_1RD0LG_1RE0RA_1RF0LG_0LE---_1RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111110 d1a=1111 *)
Lemma sbc7_3267_13 : ~halts (TM_from_str "1RB0LE_0RC0LB_1RD0LG_1RE0RA_1RF1RF_0LC---_1RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_3267_14 : ~halts (TM_from_str "1RB0LE_0RC0LB_1RD0RB_1LA0RF_0LF---_1LG0RE_1RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.
