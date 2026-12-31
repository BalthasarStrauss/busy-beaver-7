(* SBC7_9940.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9940) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9940_00 : ~halts (TM_from_str "1RB1LF_0RC1RE_0RD0RB_1RE1RA_1RF0LA_0LE1RG_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9940_01 : ~halts (TM_from_str "1RB1LF_0RC1RE_0RD0RB_1RE1RA_1RF0LA_0LE1RG_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_9940_02 : ~halts (TM_from_str "1RB1LF_0RC1RE_0RD0RG_1LA0RF_0RF1RC_0LD1RE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F F D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_9940_03 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LD0RG_1LB1LE_0LD0LA_1RG---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LE_1RD0LG_1RB1RE_0RD0RA_1LG---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [1;0;0;1;0;0] [0;1;0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101111 d1=111111 d1a=1111 *)
Lemma sbc7_9940_04 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LD1LC_1LE1LG_1LA0RB_1LC1LF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LE_1RD1RC_1RE1RG_1RA0LB_1RC1RF_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9940_05 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LD1RB_0LB0LA_0LA---_0LG0RC_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LE_1RD1LB_0RB0RA_0RA---_0RG0LC_1LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9940_06 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LD1RB_0LB0LE_0LA1RG_1LE0RC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LE_1RD1LB_0RB0RE_0RA1LG_1RE0LC_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_9940_07 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LD1RB_0RD1LE_0LA1LG_1LD0RC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LE_1RD1LB_0LD1RE_0RA1RG_1RD0LC_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_9940_08 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LD1RB_0RD1LE_0LA1LG_1LD0RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LE_1RD1LB_0LD1RE_0RA1RG_1RD0LG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0010 d1=0011 d1a=01 *)
Lemma sbc7_9940_09 : ~halts (TM_from_str "1RB1LF_0RC1RE_1RD0RB_0LB0LA_1RF0RG_1LD1LA_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C B (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;0;1;0] [0;0;1;1] [1;1;1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=0011 d1a=01 *)
Lemma sbc7_9940_10 : ~halts (TM_from_str "1RB1LF_0RC1RE_1RD0RB_0LB0LA_1RF1RG_1LD1LA_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;0;1;0] [0;0;1;1] [1;1;1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_9940_11 : ~halts (TM_from_str "1RB1LF_0RC1RE_1RD0RD_0LB1RF_0LA---_0LG0RG_1LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_9940_12 : ~halts (TM_from_str "1RB1LF_0RC1RE_1RD1RA_1LB---_0RG1RF_0LA0LE_1RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B A (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_9940_13 : ~halts (TM_from_str "1RB1LF_0RC1RE_1RD1RB_0LB---_0LA1LG_1LE0RC_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LE_1LD1LB_0RB---_0RA1RG_1RE0LC_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_9940_14 : ~halts (TM_from_str "1RB1LF_0RC1RF_0RD0LG_1LE1RE_0RA---_0LG0RB_0LA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.
