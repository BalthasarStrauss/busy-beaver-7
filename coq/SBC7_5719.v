(* SBC7_5719.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5719) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5719_00 : ~halts (TM_from_str "1RB0RE_0LC---_0RF0LD_1LE1LD_1RA1RC_1RE0RG_0RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5719_01 : ~halts (TM_from_str "1RB0RE_0LC---_0RF1RD_0RE0RB_0LF1RC_1LG0RD_0LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_5719_02 : ~halts (TM_from_str "1RB0RE_0LC---_1LC0RD_1LE1RA_1LF1RC_1LG1LF_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1RC0LD_1RE1LA_1RF1LC_1RG1RF_1LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5719_03 : ~halts (TM_from_str "1RB0RE_0LC---_1LD0LB_1RA0RG_1LF0RF_1LD0RC_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1RD0RB_1LA0LG_1RF0LF_1RD0LC_1RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_5719_04 : ~halts (TM_from_str "1RB0RE_0LC---_1LD0LB_1RA1LF_0RF0RG_1LB0RG_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1RD0RB_1LA1RF_0LF0LG_1RB0LG_1RD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=110101 d1a=1101 *)
Lemma sbc7_5719_05 : ~halts (TM_from_str "1RB0RE_0LC---_1LD0LB_1RA1LF_0RF0RG_1LB0RG_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1RD0RB_1LA1RF_0LF0LG_1RB0LG_1RG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;0;1;0;1] [0;0;1;0;0;1] [1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_5719_06 : ~halts (TM_from_str "1RB0RE_0LC---_1LD0LB_1RA1LF_0RF1LE_1LB0RG_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1RD0RB_1LA1RF_0LF1RE_1RB0LG_1RD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=110101 d1a=1101 *)
Lemma sbc7_5719_07 : ~halts (TM_from_str "1RB0RE_0LC---_1LD0LB_1RA1LF_0RF1LE_1LB0RG_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1RD0RB_1LA1RF_0LF1RE_1RB0LG_1RG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;0;1;0;1] [0;0;1;0;0;1] [1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111000 d1=111010 d1a=11101 *)
Lemma sbc7_5719_08 : ~halts (TM_from_str "1RB0RE_0LC---_1LD0LB_1RA1LF_0RF1RD_1LB0RG_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1RD0RB_1LA1RF_0LF1LD_1RB0LG_1RG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1;1;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_5719_09 : ~halts (TM_from_str "1RB0RE_0LC---_1LD1LC_1RA0LA_0LG0RF_0LG1RF_0RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1RD1RC_1LA0RA_0RG0LF_0RG1LF_0LD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_5719_10 : ~halts (TM_from_str "1RB0RE_0LC---_1LD1LC_1RA0LA_1RA0RF_0LG1RF_0RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1RD1RC_1LA0RA_1LA0LF_0RG1LF_0LD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_5719_11 : ~halts (TM_from_str "1RB0RE_0LC---_1LD1LC_1RA0LA_1RA0RF_0LG1RF_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1RD1RC_1LA0RA_1LA0LF_0RG1LF_0LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_5719_12 : ~halts (TM_from_str "1RB0RE_0LC---_1LD1LC_1RA0LA_1RA1RF_0LA1RG_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1RD1RC_1LA0RA_1LA1LF_0RA1LG_1RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_5719_13 : ~halts (TM_from_str "1RB0RE_0LC---_1LD1LC_1RA0LA_1RA1RF_0LA1RG_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1RD1RC_1LA0RA_1LA1LF_0RA1LG_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_5719_14 : ~halts (TM_from_str "1RB0RE_0LC---_1LD1LC_1RA0LA_1RA1RF_1LF1RG_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1RD1RC_1LA0RA_1LA1LF_1RF1LG_1RC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
