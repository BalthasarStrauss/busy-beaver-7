(* SBC7_620.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 620) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_620_00 : ~halts (TM_from_str "1RB---_1LC0RA_0LD0RD_0LF0RE_1LC1RF_1RA0LG_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_620_01 : ~halts (TM_from_str "1RB---_1LC0RA_0LD0RD_0LF0RE_1LC1RF_1RA0LG_1RC1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_620_02 : ~halts (TM_from_str "1RB---_1LC0RA_0LD1LC_1RD1RE_1RG0RF_1RE0RD_0LB0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_620_03 : ~halts (TM_from_str "1RB---_1LC0RA_0LD1RC_0RA1RE_1LF0LE_0LB1LG_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0RD1LC_0LA1LE_1RF0RE_0RB1RG_0LE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_620_04 : ~halts (TM_from_str "1RB---_1LC0RA_0LE0RD_1LG1RE_1LF0RF_1RB0LD_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0RE0LD_1RG1LE_1RF0LF_1LB0RD_0RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_620_05 : ~halts (TM_from_str "1RB---_1LC0RA_0LF0RD_1RG1RE_1LE0RF_1RA1LG_0LC0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_620_06 : ~halts (TM_from_str "1RB---_1LC0RA_0RC1RD_1LE0RB_1RB0LF_1LG0RA_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LC1LD_1RE0LB_1LB0RF_1RG0LA_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_620_07 : ~halts (TM_from_str "1RB---_1LC0RA_0RC1RD_1LE0RB_1RB0LF_1LG0RE_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LC1LD_1RE0LB_1LB0RF_1RG0LE_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_620_08 : ~halts (TM_from_str "1RB---_1LC0RA_0RD1RC_1LE1LA_1LF0LG_1LG1LE_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LD1LC_1RE1RA_1RF0RG_1RG1RE_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_620_09 : ~halts (TM_from_str "1RB---_1LC0RA_0RD1RC_1LE1RG_1LF0LG_1LG1LE_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LD1LC_1RE1LG_1RF0RG_1RG1RE_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_620_10 : ~halts (TM_from_str "1RB---_1LC0RA_0RE0RD_1RA1RC_1LF0LE_0LD0LG_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000 d1=100 d1a=1 *)
Lemma sbc7_620_11 : ~halts (TM_from_str "1RB---_1LC0RA_1LD0LC_1LE0LC_1RF1LC_0LG0RF_0RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F F (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0;0] [1;0;0] [1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000 d1=010 d1a=01 *)
Lemma sbc7_620_12 : ~halts (TM_from_str "1RB---_1LC0RA_1LD0LC_1LE1RE_1RF1LC_0LG0RF_0RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F F (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0;0] [0;1;0] [1;1;1] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_620_13 : ~halts (TM_from_str "1RB---_1LC0RA_1LD0LC_1RE0LF_0RF0RA_1LG0RD_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD0RC_1LE0RF_0LF0LA_1RG0LD_0RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_620_14 : ~halts (TM_from_str "1RB---_1LC0RA_1LD0LC_1RE0LG_1RF0RD_0LB0RG_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1RD0RC_1LE0RG_1LF0LD_0RB0LG_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
