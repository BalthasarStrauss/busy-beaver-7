(* SBC7_6559.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6559) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6559_00 : ~halts (TM_from_str "1RB0RG_0RC0LA_0LD---_1RE0LE_0RF1LA_1LC1RD_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6559_01 : ~halts (TM_from_str "1RB0RG_0RC0LA_0LD0RE_1RE0LE_0RF0RG_1LC1RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6559_02 : ~halts (TM_from_str "1RB0RG_0RC0LA_0LD1LA_0RE0LF_1LF---_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RA_0RD1RA_0LE0RF_1RF---_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6559_03 : ~halts (TM_from_str "1RB0RG_0RC0LA_0LD1LD_0RE0LF_1LF1RB_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RA_0RD1RD_0LE0RF_1RF1LB_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6559_04 : ~halts (TM_from_str "1RB0RG_0RC0LA_0LD1RB_0RE0LF_1LD1LF_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RA_0RD1LB_0LE0RF_1RD1RF_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6559_05 : ~halts (TM_from_str "1RB0RG_0RC0LA_0LD1RB_0RE0LF_1LF---_0LG---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RA_0RD1LB_0LE0RF_1RF---_0RG---_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6559_06 : ~halts (TM_from_str "1RB0RG_0RC0LA_0RD0LB_1LE1RB_0LF---_0LG0LE_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RA_0LD0RB_1RE1LB_0RF---_0RG0RE_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6559_07 : ~halts (TM_from_str "1RB0RG_0RC0LA_0RD0LB_1LE1RB_0LF---_0LG0LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RA_0LD0RB_1RE1LB_0RF---_0RG0RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_6559_08 : ~halts (TM_from_str "1RB0RG_0RC0LA_0RD0LE_1LE1LA_0LF---_0LG1LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RA_0LD0RE_1RE1RA_0RF---_0RG1RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_6559_09 : ~halts (TM_from_str "1RB0RG_0RC0LA_0RD0LE_1LE1LG_0LF---_0LG1LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RA_0LD0RE_1RE1RG_0RF---_0RG1RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_6559_10 : ~halts (TM_from_str "1RB0RG_0RC0LA_0RD0LE_1LE1RB_0LF---_0LG1LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RA_0LD0RE_1RE1LB_0RF---_0RG1RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6559_11 : ~halts (TM_from_str "1RB0RG_0RC0LA_0RD0RB_1LE1RA_0LF1RB_0LA0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_6559_12 : ~halts (TM_from_str "1RB0RG_0RC0LA_0RD0RB_1LE1RA_0LF1RB_0LA1LE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_6559_13 : ~halts (TM_from_str "1RB0RG_0RC0LA_0RD0RB_1LE1RA_0LF1RB_1RE0LA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_6559_14 : ~halts (TM_from_str "1RB0RG_0RC0LA_0RD0RD_1LE1LA_0LF---_0LG0LE_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RA_0LD0LD_1RE1RA_0RF---_0RG0RE_1LB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.
