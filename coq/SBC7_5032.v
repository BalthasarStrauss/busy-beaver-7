(* SBC7_5032.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5032) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5032_00 : ~halts (TM_from_str "1RB0RB_1RC0LF_1RD0RG_1LE0RB_1RA0LF_1LE0LF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5032_01 : ~halts (TM_from_str "1RB0RB_1RC0LG_0RD0LA_1LE1LB_0LF0RB_1RC1LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0RG_0LD0RA_1RE1RB_0RF0LB_1LC1RD_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=001001 d1a=- *)
Lemma sbc7_5032_02 : ~halts (TM_from_str "1RB0RB_1RC0LG_0RD1RB_0RE0RA_1LD1RF_0LB---_1LF1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=001001 d1a=- *)
Lemma sbc7_5032_03 : ~halts (TM_from_str "1RB0RB_1RC0LG_0RD1RB_0RE0RA_1RF0LG_0LB---_1LF1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=001001 d1a=- *)
Lemma sbc7_5032_04 : ~halts (TM_from_str "1RB0RB_1RC0LG_0RD1RB_0RE0RA_1RF1RF_0LB---_1LF1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_5032_05 : ~halts (TM_from_str "1RB0RB_1RC0LG_1LD1RE_---0LE_0RF1LF_1LA0RB_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=- *)
Lemma sbc7_5032_06 : ~halts (TM_from_str "1RB0RB_1RC0LG_1RD0RB_1RE1RA_1LF0RG_---1LB_0LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=111001 d1a=- *)
Lemma sbc7_5032_07 : ~halts (TM_from_str "1RB0RB_1RC0LG_1RD0RC_1RE1RA_1LF0RG_---1LB_0LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;0;0;1] [1;1;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=- *)
Lemma sbc7_5032_08 : ~halts (TM_from_str "1RB0RB_1RC0LG_1RD1LD_1RE1RA_1LF0RG_---1LB_0LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=- *)
Lemma sbc7_5032_09 : ~halts (TM_from_str "1RB0RB_1RC0LG_1RD1RC_1RE1RA_1LF0RG_---1LB_0LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5032_10 : ~halts (TM_from_str "1RB0RB_1RC0RA_0RD1RC_1LE---_1LF0LG_1LG1LE_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LA_0LD1LC_1RE---_1RF0RG_1RG1RE_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_5032_11 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD0RA_1RA0LE_0LC0LF_1LE0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LA_1RD0LA_1LA0RE_0RC0RF_1RE0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5032_12 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD1RC_1LF1LE_0LC0LD_1LG---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LA_1RD1LC_1RF1RE_0RC0RD_1RG---_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5032_13 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD1RF_1RA1LE_1RD0LC_0RE0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5032_14 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD1RF_1RA1LE_1RD0LC_0RG0RA_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.
