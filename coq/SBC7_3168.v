(* SBC7_3168.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3168) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_3168_00 : ~halts (TM_from_str "1RB0LE_0RC---_1LC0RD_1LG0RA_1LF0RA_0LA1RG_0RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3168_01 : ~halts (TM_from_str "1RB0LE_0RC---_1LD---_1RA0RF_1RF1LA_1LG1RD_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3168_02 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0LE_1RA0RF_1RF1LC_1LG1RD_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3168_03 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0LF_1RA0RG_1RB1LA_1RG1LF_1LF1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_3168_04 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0LG_1RE0LC_1LD1RF_1LD0RA_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=101011 d1a=1 *)
Lemma sbc7_3168_05 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RB_1RE0LG_1LD1RF_1LD0RA_1RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3168_06 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RD_0LA0RB_1RF---_1LF0LG_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LD_0RA0LB_1LF---_1RF0RG_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3168_07 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RD_0LA0RB_1RF0LG_1LE---_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LD_0RA0LB_1LF0RG_1RE---_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3168_08 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RD_0LA0RG_1LF---_1LC0LD_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LD_0RA0LG_1RF---_1RC0RD_0RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3168_09 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RD_0LA0RG_1LF---_1LC0LD_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LD_0RA0LG_1RF---_1RC0RD_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3168_10 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RD_0LA1LB_1RF0LD_1LF1LG_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LD_0RA1RB_1LF0RD_1RF1RG_1RC1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3168_11 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RE_1RA0RA_1RG1LF_1RC1LD_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3168_12 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RE_1RA0RB_1RD1LF_1RC0LG_1LF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3168_13 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RE_1RA0RB_1RD1LF_1RC1LG_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3168_14 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RE_1RA0RG_0LF1LF_1RC0LG_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
