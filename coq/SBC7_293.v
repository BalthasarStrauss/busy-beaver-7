(* SBC7_293.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 293) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_293_00 : ~halts (TM_from_str "1RB---_0RC0LC_0LD0RD_1RE1LG_0RF0LC_1LC1LA_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_0RD0LD_1LE1RG_0LF0RC_1RC1RA_0RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_293_01 : ~halts (TM_from_str "1RB---_0RC0LC_0LD0RD_1RE1LG_0RF0LC_1LC1LD_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_0RD0LD_1LE1RG_0LF0RC_1RC1RD_0RE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_293_02 : ~halts (TM_from_str "1RB---_0RC0LC_0LD0RE_0LE0RG_1RG1LF_1LD1LA_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_0RD0LE_0RE0LG_1LG1RF_1RD1RA_0LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_293_03 : ~halts (TM_from_str "1RB---_0RC0LC_0LD1RG_0RE1LD_1LF1RF_0LG0RA_1RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_293_04 : ~halts (TM_from_str "1RB---_0RC0LC_0RD0LE_1LE0LA_0LF0LA_1LG0RA_0RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_0LD0RE_1RE0RA_0RF0RA_1RG0LA_0LE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_293_05 : ~halts (TM_from_str "1RB---_0RC0LC_0RD0LE_1LE0LA_0LF1LF_1LG0RA_0RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_0LD0RE_1RE0RA_0RF1RF_1RG0LA_0LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_293_06 : ~halts (TM_from_str "1RB---_0RC0LC_0RD0LE_1LE1LG_0LF0LA_1LG0RA_0RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_0LD0RE_1RE1RG_0RF0RA_1RG0LA_0LE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_293_07 : ~halts (TM_from_str "1RB---_0RC0LC_0RD0LG_1LE1RF_0LF0LA_1RC1LE_1LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_293_08 : ~halts (TM_from_str "1RB---_0RC0LC_1LA1LD_1RE0LB_1RF1RD_1LD0RG_0RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_293_09 : ~halts (TM_from_str "1RB---_0RC0LC_1LB1LD_1LE0RB_0LA0RF_0RG1RF_1LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_1RB1RD_1RE0LB_0RA0LF_0LG1LF_1RG1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_293_10 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0LF_0RE1RB_1LF1RD_0LG0LA_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_1RD0RF_0LE1LB_1RF1LD_0RG0RA_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_293_11 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0LF_0RE1RB_1LF1RD_0LG0LA_1LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_1RD0RF_0LE1LB_1RF1LD_0RG0RA_1RC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_293_12 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0LF_0RE1RB_1LF1RD_0LG0LA_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_1RD0RF_0LE1LB_1RF1LD_0RG0RA_1LF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_293_13 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0RD_0LE0RG_1RA1LF_0LC0RB_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0100 d1a=- *)
Lemma sbc7_293_14 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0RD_0LE0RG_1RA1LF_0LC0RD_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
