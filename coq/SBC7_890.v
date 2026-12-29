(* SBC7_890.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 890) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_890_00 : ~halts (TM_from_str "1RB---_1LC1RG_0RF0LD_1LE1LA_0LC1LC_1RB0LE_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0LF0RD_1RE1RA_0RC1RC_1LB0RE_0RG0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_890_01 : ~halts (TM_from_str "1RB---_1LC1RG_0RF1LD_0LE0RF_1RF0LF_0RB1LD_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_890_02 : ~halts (TM_from_str "1RB---_1LC1RG_0RF1LD_0LE0RF_1RF0LF_0RB1LD_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010 d1=011 d1a=- *)
Lemma sbc7_890_03 : ~halts (TM_from_str "1RB---_1LC1RG_0RF1RD_0LG0LE_1RC1LF_0RD0LD_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0LF1LD_0RG0RE_1LC1RF_0LD0RD_1RE1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_890_04 : ~halts (TM_from_str "1RB---_1LC1RG_0RG0LD_1LE1LC_1RF1RC_0LG1RA_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_890_05 : ~halts (TM_from_str "1RB---_1LC1RG_0RG0LD_1LE1LC_1RF1RC_0RD1RA_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_890_06 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_0RD1LE_1LF0LB_0LG0RF_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_0LD1RE_1RF0RB_0RG0LF_0LA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_890_07 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_1RE0RG_1LD0RF_1RD1LA_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_890_08 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LD_1LE0LC_1LF1LD_0LG0RF_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RD_1RE0RC_1RF1RD_0RG0LF_0LA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G E D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_890_09 : ~halts (TM_from_str "1RB---_1LC1RG_1LD1RC_0LF1LE_0LG0LD_0RA0RF_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD1LC_0RF1RE_0RG0RD_0LA0LF_0LB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_890_10 : ~halts (TM_from_str "1RB---_1LC1RG_1LD1RC_0LF1LE_1LD0LD_1LA0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD1LC_0RF1RE_1RD0RD_1RA0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_890_11 : ~halts (TM_from_str "1RB---_1LC1RG_1LD1RC_0LF1LE_1LD0LD_1LA0RA_0LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD1LC_0RF1RE_1RD0RD_1RA0LA_0RF0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_890_12 : ~halts (TM_from_str "1RB---_1LC1RG_1LD1RC_0LF1LE_1LD0LD_1LA0RA_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD1LC_0RF1RE_1RD0RD_1RA0LA_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_890_13 : ~halts (TM_from_str "1RB---_1LC1RG_1LD1RC_0LF1LE_1LD0LD_1LG0RA_1RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RD1LC_0RF1RE_1RD0RD_1RG0LA_1LF0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_890_14 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0LD_0RB1LE_0LF0LC_1LA0RA_0LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RE0RD_0LB1RE_0RF0RC_1RA0LA_0RF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
